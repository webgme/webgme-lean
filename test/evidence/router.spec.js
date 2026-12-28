/*eslint-env node, mocha*/
/**
 * The evidence store as a router inside WebGME, with login on: a commit is heard from WebGME's storage and checked with
 * the rights of the user who made it, and the page shows a project only to users who may read it
 * (docs/evidence-store.md). WebGME keeps users in MongoDB when login is on: MONGO_URL names the server (CI starts one);
 * without it the test is skipped. Projects and results are kept in memory. No Lean runs, since the project has no rules.
 */
(process.env.MONGO_URL ? describe : describe.skip)('evidence router with login', function () {
    var testFixture = require('../globals'),
        assert = require('assert'),
        path = require('path'),
        gmeConfig = testFixture.getGmeConfig(),
        logger = testFixture.logger.fork('evidenceRouter'),
        requirejs = testFixture.WebGME.requirejs,
        Storage = requirejs('common/storage/nodestorage'),
        STORAGE = requirejs('common/storage/constants'),
        PROJECT = 'ann+Demo',
        server,
        storage,
        commitHash;

    this.timeout(60000);

    function basic(user) {
        return {Authorization: 'Basic ' + Buffer.from(user + ':pw-' + user).toString('base64')};
    }

    function get(route, user) {
        return fetch(server.getUrl() + route, {headers: user ? basic(user) : {}, redirect: 'manual'});
    }

    async function waitFor(test) {
        for (var i = 0; i < 300; i += 1) {
            var value = await test();
            if (value) {
                return value;
            }
            await new Promise(function (resolve) { setTimeout(resolve, 100); });
        }
        throw new Error('timed out');
    }

    before(async function () {
        gmeConfig.authentication.enable = true;
        gmeConfig.authentication.allowGuests = false;
        gmeConfig.authentication.gmeAuth.path = require.resolve('webgme-engine/src/server/middleware/auth/gmeauth.js');
        gmeConfig.mongo.uri = process.env.MONGO_URL.replace(/\/$/, '') + '/webgme_lean_router_' + process.pid;
        gmeConfig.rest.components.evidence = {
            src: path.join(__dirname, '../../src/routers/evidence/evidence.js'),
            mount: 'evidence',
            options: {mongoUri: 'memory', projects: [{projectId: PROJECT}]}
        };
        server = new testFixture.WebGME.standaloneServer(gmeConfig);
        await server.start();
        await server.__gmeAuth.addUser('ann', 'ann@example.org', 'pw-ann', true, {});
        await server.__gmeAuth.addUser('bob', 'bob@example.org', 'pw-bob', true, {});

        var response = await fetch(server.getUrl() + '/api/projects/ann/Demo', {
            method: 'PUT', headers: Object.assign({'Content-Type': 'application/json'}, basic('ann')),
            body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})
        });
        assert.strictEqual(response.status, 204, await response.text());

        // Ann commits through the websocket, as the editor does.
        var token = await server.__gmeAuth.generateJWTokenForAuthenticatedUser('ann');
        storage = Storage.createStorage(server.getUrl(), token, logger, gmeConfig);
        await new Promise(function (resolve) {
            storage.open(function (state) {
                if (state === STORAGE.CONNECTED) {
                    resolve();
                }
            });
        });
        var project = await new Promise(function (resolve, reject) {
            storage.openProject(PROJECT, function (err, opened) { return err ? reject(err) : resolve(opened); });
        });
        var core = new testFixture.Core(project, {globConf: gmeConfig, logger: logger});
        var parent = (await project.getBranches()).master;
        var commit = await new Promise(function (resolve, reject) {
            project.loadObject(parent, function (err, obj) { return err ? reject(err) : resolve(obj); });
        });
        var root = await core.loadRoot(commit.root);
        core.setAttribute(root, 'name', 'Renamed by Ann');
        var persisted = core.persist(root);
        var result = await project.makeCommit('master', [parent], persisted.rootHash, persisted.objects, 'rename');
        assert.strictEqual(result.status, STORAGE.SYNCED);
        commitHash = result.hash;
    });

    after(async function () {
        if (storage) {
            await new Promise(function (resolve) { storage.close(resolve); });
        }
        if (server) {
            await server.__gmeAuth.unload();
            await new Promise(function (resolve) { server.stop(resolve); });
        }
        var {MongoClient} = require('mongodb'), client = new MongoClient(gmeConfig.mongo.uri);
        await client.connect();
        await client.db().dropDatabase();
        await client.close();
    });

    it('checks the commit with the rights of the user who made it', async function () {
        var query = '?project=' + encodeURIComponent(PROJECT);
        var row = await waitFor(async function () {
            var commits = await (await get('/evidence/api/commits' + query, 'ann')).json();
            var mine = commits.find(function (item) { return item.hash === commitHash; });
            return mine && ['passed', 'failed', 'error'].includes(mine.evidence.status) ? mine : null;
        });
        // WebGME ran CheckWithLean for Ann: the project simply has no rules. A refused call would say "answered 401".
        assert.strictEqual(row.evidence.status, 'error');
        assert.ok(/No rule set/.test(row.evidence.error), row.evidence.error);
        assert.deepStrictEqual(row.updater, ['ann']);
    });

    it('shows the project only to users who may read it', async function () {
        var query = '?project=' + encodeURIComponent(PROJECT) + '&commit=' + encodeURIComponent(commitHash);
        assert.deepStrictEqual((await (await get('/evidence/api/projects', 'ann')).json()).projects, [PROJECT]);
        assert.deepStrictEqual((await (await get('/evidence/api/projects', 'bob')).json()).projects, []);
        assert.strictEqual((await get('/evidence/api/commits' + query, 'bob')).status, 404);
        assert.strictEqual((await get('/evidence/api/commit' + query, 'bob')).status, 404);
        assert.strictEqual((await get('/evidence/api/commit' + query, 'ann')).status, 200);
        assert.notStrictEqual((await get('/evidence/api/projects')).status, 200);
    });

    it('lets a user who may read the project ask for a check, and nobody else', async function () {
        function ask(user) {
            return fetch(server.getUrl() + '/evidence/api/check', {
                method: 'POST', headers: Object.assign({'Content-Type': 'application/json'}, basic(user)),
                body: JSON.stringify({projectId: PROJECT, commitHash: commitHash})
            });
        }
        var refused = await ask('bob');
        assert.strictEqual(refused.status, 404, await refused.text());
        assert.strictEqual((await ask('ann')).status, 202);
    });
});
