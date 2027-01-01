/*eslint-env node, mocha*/
/**
 * The evidence store, as a router inside WebGME, keeps the run record of each proof in its own store and gives it for
 * download; the checks write nothing to WebGME's blob storage (docs/evidence-store.md#what-is-stored). Lean runs: one
 * rule on the Compounds of WebGME's SignalFlowSystem seed. Results are kept in memory; no login.
 */
describe('evidence store: run records', function () {
    var testFixture = require('../globals'),
        assert = require('assert'),
        path = require('path'),
        AdmZip = require('adm-zip'),
        gmeConfig = testFixture.getGmeConfig(),
        logger = testFixture.logger.fork('evidenceRecords'),
        requirejs = testFixture.WebGME.requirejs,
        Storage = requirejs('common/storage/nodestorage'),
        STORAGE = requirejs('common/storage/constants'),
        guest = gmeConfig.authentication.guestAccount,
        PROJECT = guest + '+Records',
        server,
        storage,
        commitHash;

    this.timeout(600000);

    function get(route) {
        return fetch(server.getUrl() + route);
    }

    // The files in WebGME's blob storage (WebGME does not list them over REST).
    async function blobs() {
        var fs = require('fs'), dir = path.resolve(gmeConfig.blob.fsDir);
        return fs.existsSync(dir) ? fs.readdirSync(dir, {recursive: true}).length : 0;
    }

    async function waitFor(test) {
        for (var i = 0; i < 3000; i += 1) {
            var value = await test();
            if (value) {
                return value;
            }
            await new Promise(function (resolve) { setTimeout(resolve, 200); });
        }
        throw new Error('timed out');
    }

    before(async function () {
        gmeConfig.rest.components.evidence = {
            src: path.join(__dirname, '../../src/routers/evidence/evidence.js'),
            mount: 'evidence',
            options: {mongoUri: 'memory', notify: false, projects: [{projectId: PROJECT, constraintsOnly: ['Compound']}]}
        };
        server = new testFixture.WebGME.standaloneServer(gmeConfig);
        await server.start();
        var response = await fetch(server.getUrl() + '/api/projects/' + guest + '/Records', {
            method: 'PUT', headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})
        });
        assert.strictEqual(response.status, 204, await response.text());
    });

    after(async function () {
        if (storage) {
            await new Promise(function (resolve) { storage.close(resolve); });
        }
        if (server) {
            await new Promise(function (resolve) { server.stop(resolve); });
        }
    });

    it('keeps the run record of a proof in the store, gives it for download, and adds nothing to the blob storage',
        async function () {
            var before = await blobs();
            storage = Storage.createStorage(server.getUrl(), '', logger, gmeConfig);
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
            core.setRegistry(root, 'constraints', JSON.stringify({scope: 'Compound',
                text: 'constraintset Own for Compound\nconstraint Named [error]\nforall c in Compound: c.name != ""'}));
            var persisted = core.persist(root);
            var result = await project.makeCommit('master', [parent], persisted.rootHash, persisted.objects, 'rules');
            assert.strictEqual(result.status, STORAGE.SYNCED);
            commitHash = result.hash;

            var query = '?project=' + encodeURIComponent(PROJECT) + '&commit=' + encodeURIComponent(commitHash);
            var rows = await waitFor(async function () {
                var all = await (await get('/evidence/api/commit' + query)).json();
                return all.length && all.every(function (row) { return row.status !== 'queued' && row.status !== 'checking'; }) ?
                    all : null;
            });
            rows.forEach(function (row) { assert.strictEqual(row.status, 'passed', JSON.stringify(row)); });

            var proof = await (await get('/evidence/api/proofs/' + rows[0].inputHash)).json();
            assert.strictEqual(proof.record, true);
            assert.strictEqual(proof.artifact, undefined);
            var download = await get('/evidence/api/proofs/' + rows[0].inputHash + '/record');
            assert.strictEqual(download.status, 200);
            assert.strictEqual(download.headers.get('content-type'), 'application/zip');
            var zip = new AdmZip(Buffer.from(await download.arrayBuffer()));
            var names = zip.getEntries().map(function (entry) { return entry.entryName; });
            assert.ok(names.indexOf('recheck/recheck.sh') !== -1, names.join(' '));
            assert.strictEqual(JSON.parse(zip.readAsText('evidence.json')).inputHash, rows[0].inputHash);

            assert.strictEqual(await blobs(), before, 'no blob was added');
            var leanRun = require('../../src/common/leanRun');
            var fs = require('fs');
            var left = path.join(leanRun.leanDirectory(), 'Generated', 'records');
            assert.deepStrictEqual(fs.existsSync(left) ? fs.readdirSync(left) : [], [], 'every record was taken');
        });
});
