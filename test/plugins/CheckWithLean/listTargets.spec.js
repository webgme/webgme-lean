/*eslint-env node, mocha*/
/**
 * CheckWithLean's listTargets, which the evidence service starts each commit with: every element outside the libraries
 * that a rule set is written for, named by where it sits in the project (docs/evidence-store.md).
 */
describe('CheckWithLean listTargets', function () {
    var testFixture = require('../../globals'),
        assert = require('assert'),
        gmeConfig = testFixture.getGmeConfig(),
        guest = gmeConfig.authentication.guestAccount,
        logger = testFixture.logger.fork('listTargets'),
        requirejs = testFixture.WebGME.requirejs,
        Storage = requirejs('common/storage/nodestorage'),
        STORAGE = requirejs('common/storage/constants'),
        server,
        storage;

    this.timeout(60000);

    // The server keeps projects in memory (config.default.js); the rule set and the twin names are committed through
    // its websocket, as WebGME's own workers do.
    before(async function () {
        server = new testFixture.WebGME.standaloneServer(gmeConfig);
        await server.start();
        var response = await fetch(server.getUrl() + '/api/projects/' + guest + '/ListTargets', {
            method: 'PUT', headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})
        });
        assert.strictEqual(response.status, 204);
        storage = Storage.createStorage(server.getUrl(), '', logger, gmeConfig);
        await new Promise(function (resolve) {
            storage.open(function (state) {
                if (state === STORAGE.CONNECTED) {
                    resolve();
                }
            });
        });
        var project = await new Promise(function (resolve, reject) {
            storage.openProject(guest + '+ListTargets', function (err, opened) { return err ? reject(err) : resolve(opened); });
        });
        var core = new testFixture.Core(project, {globConf: gmeConfig, logger: logger});
        var parent = (await project.getBranches()).master;
        var commit = await new Promise(function (resolve, reject) {
            project.loadObject(parent, function (err, obj) { return err ? reject(err) : resolve(obj); });
        });
        var root = await core.loadRoot(commit.root);
        core.setRegistry(root, 'constraints', JSON.stringify({scope: 'Compound',
            text: 'constraintset Own for Compound\nconstraint Named [error]\nforall c in Compound: c.name != ""'}));
        // Two compounds of one parent with the same name.
        var compounds = (await core.loadSubTree(root)).filter(function (node) {
            return !core.isMetaNode(node) && core.getAttribute(core.getMetaType(node) || node, 'name') === 'Compound';
        });
        var sibling = compounds.find(function (node) {
            return compounds.some(function (other) { return other !== node && core.getParent(other) === core.getParent(node); });
        });
        var twin = compounds.find(function (other) { return other !== sibling && core.getParent(other) === core.getParent(sibling); });
        core.setAttribute(twin, 'name', core.getAttribute(sibling, 'name'));
        var persisted = core.persist(root);
        var result = await project.makeCommit('master', [parent], persisted.rootHash, persisted.objects, 'rules');
        assert.strictEqual(result.status, STORAGE.SYNCED);
    });

    after(function (done) {
        storage.close(function () {
            server.stop(done);
        });
    });

    async function listTargets() {
        var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
            method: 'POST', headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({projectId: guest + '+ListTargets', branchName: 'master', activeNode: '',
                pluginConfig: {listTargets: true}})
        });
        var result = await response.json();
        assert.strictEqual(response.status, 200, JSON.stringify(result));
        var message = result.messages.find(function (item) { return item.message.indexOf('Targets: ') === 0; });
        assert.ok(message, JSON.stringify(result));
        return JSON.parse(message.message.slice('Targets: '.length));
    }

    it('names each element by the names of where it sits, and a shared name by the start of its GUID', async function () {
        var targets = await listTargets();
        assert.ok(targets.length >= 2, JSON.stringify(targets));
        targets.forEach(function (target) {
            assert.deepStrictEqual(target.sources, ['Project']);
            assert.strictEqual(target.type, 'Compound');
            assert.ok(target.node.indexOf(target.parent + '/') === 0, target.node + ' under ' + target.parent);
            assert.strictEqual(target.guid.length, 36);
            assert.ok(!/\/\d|^\//.test(target.place), 'no node path in ' + target.place);
        });
        var twins = targets.filter(function (target) { return / \([0-9a-f]{8}\)$/.test(target.place); });
        assert.strictEqual(twins.length, 2, JSON.stringify(targets.map(function (target) { return target.place; })));
        twins.forEach(function (target) {
            assert.ok(target.place.endsWith(target.name + ' (' + target.guid.slice(0, 8) + ')'), target.place);
        });
        assert.notStrictEqual(twins[0].place, twins[1].place);
    });
});
