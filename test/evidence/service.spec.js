/*eslint-env node, mocha*/

var assert = require('assert'),
    createService = require('../../src/evidence/service').createService,
    PROJECT = 'guest+Demo',
    CHECK = {id: 'c', title: 'C', projectId: PROJECT, node: '/1', scope: 'Box', text: 'constraintset C for Box'};

function hash(digit) {
    return '#' + String(digit).repeat(40);
}

// The store's interface, kept in memory.
function memoryStore() {
    var proofs = {}, rows = {};
    function key(projectId, commitHash, checkId) {
        return [projectId, commitHash, checkId].join('|');
    }
    return {
        proofs: proofs,
        row: function (commitHash) { return rows[key(PROJECT, commitHash, 'c')]; },
        proof: async function (id) { return proofs[id] || null; },
        saveProof: async function (proof) { proofs[proof._id] = proofs[proof._id] || proof; },
        evidence: async function () { return Object.values(rows); },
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

// `inputs` maps a commit to the input it generates; `overrides` changes the evidence record.
function fakeWebgme(inputs, overrides) {
    var runs = [];
    return {
        runs: runs,
        commits: async function () { return Object.keys(inputs).reverse().map(function (id) { return {_id: id}; }); },
        commit: async function (p, commitHash) { return {root: 'root of ' + commitHash}; },
        inputHash: async function (p, commitHash) { return inputs[commitHash]; },
        check: async function (p, commitHash) {
            runs.push(commitHash);
            return {artifact: 'a', evidence: Object.assign({
                commitHash: commitHash, inputHash: inputs[commitHash], status: 'passed', theorems: []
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

function commitEvent(commitHash) {
    return {event: 'COMMIT', projectId: PROJECT, data: {projectId: PROJECT, commitHash: commitHash}};
}

describe('evidence service', function () {
    it('runs Lean once for commits that generate the same input', async function () {
        var inputs = {}, store = memoryStore(), webgme, service;
        inputs[hash(1)] = 'same';
        inputs[hash(2)] = 'same';
        webgme = fakeWebgme(inputs);
        service = createService({store: store, webgme: webgme, checks: [CHECK]});
        await withServer(service, async function (post) {
            assert.strictEqual((await post('/webhook', commitEvent(hash(1)))).status, 202);
            await service.idle();
            await post('/webhook', commitEvent(hash(2)));
        });
        assert.deepStrictEqual(webgme.runs, [hash(1)]);
        assert.strictEqual(store.row(hash(1)).reused, false);
        assert.strictEqual(store.row(hash(2)).reused, true);
        assert.strictEqual(store.row(hash(2)).status, 'passed');
    });

    it('does not store a record that is about another commit', async function () {
        var inputs = {}, store = memoryStore(), service;
        inputs[hash(1)] = 'one';
        service = createService({
            store: store, webgme: fakeWebgme(inputs, {commitHash: hash(9)}), checks: [CHECK]
        });
        await withServer(service, function (post) { return post('/webhook', commitEvent(hash(1))); });
        assert.strictEqual(store.row(hash(1)).status, 'error');
        assert.deepStrictEqual(store.proofs, {});
    });

    it('does not store a run that Lean did not finish', async function () {
        var inputs = {}, store = memoryStore(), service;
        inputs[hash(1)] = 'one';
        service = createService({
            store: store, webgme: fakeWebgme(inputs, {status: 'error', error: 'stopped'}), checks: [CHECK]
        });
        await withServer(service, function (post) { return post('/webhook', commitEvent(hash(1))); });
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
        service = createService({store: store, webgme: webgme, checks: [CHECK]});
        await withServer(service, async function (post) {
            await post('/webhook', commitEvent(hash(1)));
            while (!release) {
                await new Promise(setImmediate);
            }
            await post('/webhook', commitEvent(hash(2)));
            await post('/webhook', commitEvent(hash(3)));
            await post('/webhook', commitEvent(hash(4)));
            release();
        });
        assert.deepStrictEqual(webgme.runs, [hash(1), hash(2), hash(3), hash(4)]);
    });

    it('ignores other events, unknown projects and malformed hashes', async function () {
        var webgme = fakeWebgme({}), store = memoryStore(),
            service = createService({store: store, webgme: webgme, checks: [CHECK]});
        await withServer(service, async function (post) {
            assert.strictEqual((await post('/webhook', {event: 'TAG_CREATED', projectId: PROJECT})).status, 204);
            assert.strictEqual((await post('/webhook', commitEvent('../x'))).status, 204);
            assert.strictEqual((await post('/webhook', commitEvent({$gt: ''}))).status, 204);
            await post('/webhook', Object.assign(commitEvent(hash(1)), {projectId: 'guest+Other'}));
        });
        assert.deepStrictEqual(await store.evidence(), []);
    });

    it('picks up unfinished work and missed commits after a restart', async function () {
        var inputs = {}, store = memoryStore(), webgme, service;
        inputs[hash(1)] = 'one';
        inputs[hash(2)] = 'two';
        inputs[hash(3)] = 'three';
        webgme = fakeWebgme(inputs);
        await store.setEvidence(PROJECT, hash(1), 'c', {status: 'checking'});
        service = createService({store: store, webgme: webgme, checks: [CHECK]});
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
        webgme.notify = async function (projectId, message, severity) {
            sent.push({projectId: projectId, message: message, severity: severity});
        };
        service = createService({store: store, webgme: webgme, checks: [CHECK]});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent.length, 1);
        assert.strictEqual(sent[0].projectId, PROJECT);
        assert.strictEqual(sent[0].severity, 'warning');
        assert.strictEqual(sent[0].message, 'Lean checked commit ' + hash(3).slice(1, 8) +
            ': 0 of 1 rule sets hold (C broken). Details: /evidence/?project=guest%2BDemo');

        await withServer(service, async function (post) {
            await post('/webhook', commitEvent(hash(1)));
        });
        assert.strictEqual(sent.length, 2);
        assert.ok(sent[1].message.startsWith('Lean checked commit ' + hash(1).slice(1, 8)));
    });

    it('does not notify when told not to, and keeps checking when a message fails', async function () {
        var inputs = {}, store = memoryStore(), webgme, service, sent = 0;
        inputs[hash(1)] = 'one';
        webgme = fakeWebgme(inputs);
        webgme.notify = async function () { sent += 1; throw new Error('no endpoint'); };
        service = createService({store: store, webgme: webgme, checks: [CHECK], notify: false});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent, 0);
        service = createService({store: memoryStore(), webgme: webgme, checks: [CHECK]});
        await service.catchUp();
        await service.idle();
        assert.strictEqual(sent, 1);
    });

    it('serves the page with the words the editor uses', async function () {
        var service = createService({store: memoryStore(), webgme: fakeWebgme({}), checks: [CHECK]});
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
});
