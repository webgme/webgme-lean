/*eslint-env node, mocha*/
/**
 * CheckWithLean's listTargets, which the evidence service starts each commit with: every element outside the libraries
 * that a rule set is written for, named by where it sits in the project (docs/evidence-store.md).
 */
describe('CheckWithLean listTargets', function () {
    var testFixture = require('../../globals'),
        assert = require('assert'),
        path = require('path'),
        gmeConfig = testFixture.getGmeConfig(),
        logger = testFixture.logger.fork('listTargets'),
        projectName = 'ListTargets',
        storage,
        gmeAuth,
        project,
        commitHash;

    this.timeout(60000);

    before(async function () {
        gmeAuth = await testFixture.clearDBAndGetGMEAuth(gmeConfig, projectName);
        storage = testFixture.getMemoryStorage(logger, gmeConfig, gmeAuth);
        await storage.openDatabase();
        var imported = await testFixture.importProject(storage, {
            projectSeed: path.join(require.resolve('webgme-engine/package.json'), '../seeds/SignalFlowSystem.webgmex'),
            projectName: projectName, branchName: 'master', logger: logger, gmeConfig: gmeConfig
        });
        project = imported.project;
        var core = new testFixture.Core(project, {globConf: gmeConfig, logger: logger});
        var root = await core.loadRoot(imported.rootHash);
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
        commitHash = (await project.makeCommit('master', [imported.commitHash], persisted.rootHash, persisted.objects, 'rules')).hash;
    });

    after(async function () {
        await storage.closeDatabase();
        await gmeAuth.unload();
    });

    function listTargets() {
        var manager = new testFixture.WebGME.PluginCliManager(null, logger, gmeConfig);
        return new Promise(function (resolve, reject) {
            manager.executePlugin('CheckWithLean', {listTargets: true}, {
                project: project, commitHash: commitHash, branchName: 'master', activeNode: '', namespace: ''
            }, function (err, result) {
                if (err) {
                    return reject(err);
                }
                var message = result.messages.find(function (item) { return item.message.indexOf('Targets: ') === 0; });
                resolve(JSON.parse(message.message.slice('Targets: '.length)));
            });
        });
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
