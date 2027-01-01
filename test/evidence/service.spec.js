/*eslint-env node, mocha*/

var assert = require('assert'),
    createService = require('../../src/evidence/service').createService,
    PROJECT = 'guest+Demo',
    PROJECTS = [{projectId: PROJECT}],
    TARGET = {node: '/1', name: 'Box 1', type: 'Box', sources: ['Project']};

function hash(digit) {
    return '#' + String(digit).repeat(40);
}

// The store's interface, kept in memory, with two helpers for the tests.
function memoryStore() {
    var proofs = {}, rows = {}, records = {};
    function key(projectId, commitHash, checkId) {
        return [projectId, commitHash, checkId].join('|');
    }
    return {
        proofs: proofs,
        row: function (commitHash, node) { return rows[key(PROJECT, commitHash, node || '/1')]; },
        proof: async function (id) { return proofs[id] || null; },
        saveProof: async function (proof) { proofs[proof._id] = proofs[proof._id] || proof; },
        saveRecord: async function (id, files) { records[id] = records[id] || files; },
        record: async function (id) { return records[id] || null; },
        evidence: async function () { return Object.values(rows); },
        commitsWithProof: async function (id) {
            return Object.values(rows).filter(function (row) { return row.inputHash === id; });
        },
        ofCommit: async function (p, c) {
            return Object.values(rows).filter(function (row) { return row.projectId === p && row.commitHash === c; });
        },
        one: async function (p, c, i) { return rows[key(p, c, i)] || null; },
        unfinished: async function () {
            return Object.values(rows).filter(function (row) {
                return row.status === 'queued' || row.status === 'checking';
            });
        },
        setEvidence: async function (p, c, i, fields) {
            rows[key(p, c, i)] = Object.assign(rows[key(p, c, i)] || {projectId: p, commitHash: c, checkId: i}, fields);
        }
    };
}

// `inputs` maps a commit to the input it generates; `overrides` changes the evidence record. One element, TARGET, is
// checked, unless `targets` is set.
function fakeWebgme(inputs, overrides) {
    var runs = [];
    return {
        runs: runs,
        targets: async function () { return this.list || [TARGET]; },
        commits: async function () { return Object.keys(inputs).reverse().map(function (id) { return {_id: id}; }); },
        commit: async function (p, commitHash) { return {root: 'root of ' + commitHash}; },
        inputHash: async function (p, commitHash) { return inputs[commitHash]; },
        check: async function (p, commitHash) {
            runs.push(commitHash);
            return {files: {'evidence.json': '{}', 'recheck/recheck.sh': 'echo ' + commitHash + '\n'}, evidence: Object.assign({
                commitHash: commitHash, inputHash: inputs[commitHash], status: 'passed',
                theorems: [{name: 'Rule_holds', kind: 'constraint', status: 'proved'}]
            }, overrides)};
        }
    };
}

async function withServer(service, action) {
    var server = service.app.listen(0, '127.0.0.1');
    await new Promise(function (resolve) { server.once('listening', resolve); });
    try {
        await action(function (path, body) {
            return fetch('http://127.0.0.1:' + server.address().port + path, {
                method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body)
            });
        });
        await service.idle();
    } finally {
        server.close();
    }
}

describe('evidence service', function () {
    it('runs Lean once for commits that generate the same input', async function () {
        var inputs = {}, store = memoryStore(), webgme, service;
        inputs[hash(1)] = 'same';
        inputs[hash(2)] = 'same';
        webgme = fakeWebgme(inputs);
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await withServer(service, async function (post) {
            await service.enqueue(PROJECT, hash(1));
            await service.idle();
            await service.enqueue(PROJECT, hash(2));
        });
        assert.deepStrictEqual(webgme.runs, [hash(1)]);
        // The run record is in the store, once for the input, and not in WebGME's blob storage.
        assert.deepStrictEqual(await store.record('same'),
            {'evidence.json': '{}', 'recheck/recheck.sh': 'echo ' + hash(1) + '\n'});
        assert.strictEqual((await store.proof('same')).record, true);
        assert.strictEqual((await store.proof('same')).artifact, undefined);
        assert.strictEqual(store.row(hash(1)).reused, false);
        assert.strictEqual(store.row(hash(2)).reused, true);
        assert.strictEqual(store.row(hash(2)).status, 'passed');
    });

    it('does not store a record that is about another commit', async function () {
        var inputs = {}, store = memoryStore(), service;
        inputs[hash(1)] = 'one';
        service = createService({
            store: store, webgme: fakeWebgme(inputs, {commitHash: hash(9)}), projects: PROJECTS
        });
        await withServer(service, function (post) { return service.enqueue(PROJECT, hash(1)); });
        assert.strictEqual(store.row(hash(1)).status, 'error');
        assert.deepStrictEqual(store.proofs, {});
    });

    it('does not store a run that Lean did not finish', async function () {
        var inputs = {}, store = memoryStore(), service;
        inputs[hash(1)] = 'one';
        service = createService({
            store: store, webgme: fakeWebgme(inputs, {status: 'error', error: 'stopped'}), projects: PROJECTS
        });
        await withServer(service, function (post) { return service.enqueue(PROJECT, hash(1)); });
        assert.strictEqual(store.row(hash(1)).error, 'stopped');
        assert.deepStrictEqual(store.proofs, {});
    });

    it('checks every commit in order when several arrive during a check', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, release, first;
        [1, 2, 3, 4].forEach(function (n) { inputs[hash(n)] = 'input ' + n; });
        webgme = fakeWebgme(inputs);
        first = webgme.check;
        webgme.check = async function (p, commitHash) {
            if (commitHash === hash(1)) {
                await new Promise(function (resolve) { release = resolve; });
            }
            return first(p, commitHash);
        };
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await withServer(service, async function (post) {
            await service.enqueue(PROJECT, hash(1));
            while (!release) {
                await new Promise(setImmediate);
            }
            await service.enqueue(PROJECT, hash(2));
            await service.enqueue(PROJECT, hash(3));
            await service.enqueue(PROJECT, hash(4));
            release();
        });
        assert.deepStrictEqual(webgme.runs, [hash(1), hash(2), hash(3), hash(4)]);
    });

    it('ignores unknown projects and malformed hashes', async function () {
        var webgme = fakeWebgme({}), store = memoryStore(),
            service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await service.enqueue(PROJECT, '../x');
        await service.enqueue(PROJECT, {$gt: ''});
        await service.enqueue('guest+Other', hash(1));
        await service.idle();
        assert.deepStrictEqual(await store.evidence(), []);
    });

    it('picks up unfinished work and missed commits after a restart', async function () {
        var inputs = {}, store = memoryStore(), webgme, service;
        inputs[hash(1)] = 'one';
        inputs[hash(2)] = 'two';
        inputs[hash(3)] = 'three';
        webgme = fakeWebgme(inputs);
        await store.setEvidence(PROJECT, hash(1), '*', {status: 'checking'});
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await service.catchUp();
        await service.idle();
        assert.deepStrictEqual(webgme.runs, [hash(1), hash(2), hash(3)]);
        assert.strictEqual(store.row(hash(1)).status, 'passed');
    });

    it('tells the clients once a commit is checked, and once after catching up', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, sent = [];
        inputs[hash(1)] = 'one';
        inputs[hash(2)] = 'two';
        inputs[hash(3)] = 'three';
        webgme = fakeWebgme(inputs, {status: 'failed'});
        webgme.notify = async function (projectId, message, url) {
            sent.push({projectId: projectId, message: message, url: url});
        };
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent.length, 1);
        assert.strictEqual(sent[0].projectId, PROJECT);
        assert.strictEqual(sent[0].message, 'Commit ' + hash(3).slice(1, 8) + ': evidence is ready');
        assert.strictEqual(sent[0].url, '/evidence/?project=guest%2BDemo&commit=%23' + '3'.repeat(40));

        await withServer(service, async function (post) {
            await service.enqueue(PROJECT, hash(1));
        });
        assert.strictEqual(sent.length, 2);
        assert.strictEqual(sent[1].message, 'Commit ' + hash(1).slice(1, 8) + ': evidence is ready');
    });

    it('does not notify when told not to, and keeps checking when a message fails', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, sent = 0;
        inputs[hash(1)] = 'one';
        webgme = fakeWebgme(inputs);
        webgme.notify = async function () { sent += 1; throw new Error('no endpoint'); };
        service = createService({store: store, webgme: webgme, projects: PROJECTS, notify: false});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent, 0);
        service = createService({store: memoryStore(), webgme: webgme, projects: PROJECTS});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent, 1);
    });

    it('checks every element a rule set is for, and sums the result up per source', async function () {
        var store = memoryStore(), webgme, service, inputs = {};
        inputs[hash(1)] = 'one';
        webgme = fakeWebgme(inputs);
        webgme.list = [{node: '/1', name: 'A', type: 'GSN', sources: ['Lib']},
            {node: '/2', name: 'B', type: 'GSN', sources: ['Lib']},
            {node: '/3', name: 'C', type: 'Reqs', sources: ['Project']}];
        webgme.inputHash = async function (p, commitHash, check) { return 'input of ' + check.node; };
        webgme.check = async function (p, commitHash, check) {
            webgme.runs.push(check.node + (check.constraintsOnly ? ' without META' : ''));
            return {files: {}, evidence: {commitHash: commitHash, inputHash: 'input of ' + check.node,
                status: check.node === '/2' ? 'failed' : 'passed',
                librarySets: check.node === '/3' ? [] : [{library: 'Lib', rules: [{name: 'R', as: 'Lib__R'}]}],
                theorems: check.node === '/3' ? [{name: 'Own_holds', kind: 'constraint', status: 'proved'}] : [
                    {name: 'Lib__R_holds', kind: 'constraint', status: check.node === '/2' ? 'failed' : 'proved',
                        brokenBy: check.node === '/2' ? [{id: 'x'}, {id: 'y'}] : []},
                    {name: '_m_holds', kind: 'meta', status: 'proved'}]}};
        };
        service = createService({store: store, webgme: webgme, projects: [{projectId: PROJECT, constraintsOnly: ['Reqs']}]});
        await withServer(service, function (post) { return service.enqueue(PROJECT, hash(1)); });
        assert.deepStrictEqual(webgme.runs, ['/1', '/2', '/3 without META']);
        var commit = store.row(hash(1), '*');
        assert.strictEqual(commit.status, 'failed');
        assert.strictEqual(commit.targets, 3);
        assert.deepStrictEqual(commit.sources, {
            Lib: {status: 'failed', failedIn: 1, of: 2, broken: 2},
            Metamodel: {status: 'passed', failedIn: 0, of: 2, broken: 0},
            Project: {status: 'passed', failedIn: 0, of: 1, broken: 0}
        });
        assert.strictEqual(store.row(hash(1), '/3').name, 'C');
    });

    it('says so when no rule set is written for any element', async function () {
        var store = memoryStore(), webgme = fakeWebgme({}), service;
        webgme.list = [];
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await withServer(service, function (post) { return service.enqueue(PROJECT, hash(1)); });
        assert.strictEqual(store.row(hash(1), '*').status, 'error');
        assert.ok(/No rule set/.test(store.row(hash(1), '*').error));
    });

    it('serves the page with the words the editor uses', async function () {
        var service = createService({store: memoryStore(), webgme: fakeWebgme({}), projects: PROJECTS});
        var server = await new Promise(function (resolve) {
            var started = service.app.listen(0, '127.0.0.1', function () { resolve(started); });
        });
        var base = 'http://127.0.0.1:' + server.address().port;
        try {
            assert.ok((await (await fetch(base + '/')).text()).includes('<script src="verdicts.js">'));
            var script = await fetch(base + '/verdicts.js');
            assert.strictEqual(script.status, 200);
            assert.ok(/leanVerdicts/.test(await script.text()));
        } finally {
            server.close();
        }
    });
    it('checks a commit as the user who made it, and a missed one as its author', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, users = [];
        inputs[hash(1)] = 'one';
        inputs[hash(2)] = 'two';
        webgme = fakeWebgme(inputs);
        webgme.commits = async function () { return [{_id: hash(2), updater: ['bob']}, {_id: hash(1), updater: ['ann']}]; };
        webgme.as = function (user) {
            users.push(user);
            return webgme;
        };
        service = createService({store: store, webgme: webgme, projects: PROJECTS});
        await service.enqueue(PROJECT, hash(1), 'ann');
        await service.idle();
        assert.strictEqual(store.row(hash(1), '*').checkedAs, 'ann');
        users.length = 0;
        await service.catchUp();
        await service.idle();
        // The commits are listed as the project's owner, and the missed one is checked as its author.
        assert.deepStrictEqual(users, ['guest', 'bob']);
        assert.strictEqual(store.row(hash(2), '*').checkedAs, 'bob');
    });

    it('shows a project, its commits and its proofs only to users who may read it', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, server, base, asked = [];
        inputs[hash(1)] = 'one';
        webgme = fakeWebgme(inputs);
        service = createService({
            store: store, webgme: webgme, projects: PROJECTS,
            userOf: function (req) { return req.headers['x-user']; },
            canRead: async function (user, projectId) { return user === 'ann' && projectId === PROJECT; }
        });
        await service.enqueue(PROJECT, hash(1), 'ann');
        await service.idle();
        server = await new Promise(function (resolve) {
            var started = service.app.listen(0, '127.0.0.1', function () { resolve(started); });
        });
        base = 'http://127.0.0.1:' + server.address().port;
        function get(path, user) { return fetch(base + path, {headers: {'x-user': user}}); }
        function check(user) {
            return fetch(base + '/api/check', {method: 'POST', headers: {'Content-Type': 'application/json', 'x-user': user},
                body: JSON.stringify({projectId: PROJECT, commitHash: hash(1)})});
        }
        try {
            var query = '?project=' + encodeURIComponent(PROJECT) + '&commit=' + encodeURIComponent(hash(1));
            assert.deepStrictEqual((await (await get('/api/projects', 'ann')).json()).projects, [PROJECT]);
            assert.deepStrictEqual((await (await get('/api/projects', 'eve')).json()).projects, []);
            ['/api/commits' + query, '/api/commit' + query, '/api/proofs/one', '/api/proofs/one/record'].forEach(function (path) {
                asked.push(get(path, 'ann').then(function (res) { assert.strictEqual(res.status, 200, 'ann ' + path); }));
                asked.push(get(path, 'eve').then(function (res) { assert.strictEqual(res.status, 404, 'eve ' + path); }));
            });
            await Promise.all(asked);
            var record = await get('/api/proofs/one/record', 'ann');
            assert.strictEqual(record.headers.get('content-type'), 'application/zip');
            assert.strictEqual(Buffer.from(await record.arrayBuffer()).readUInt32LE(0), 0x04034b50);
            assert.strictEqual((await check('eve')).status, 404);
            assert.strictEqual((await check('ann')).status, 202);
        } finally {
            server.close();
        }
    });
});
