/*eslint-env node, mocha*/
/**
 * The second reader of a WebGME project (src/common/rawProject.js, research/translation-check/plan.md, Task 4) must find
 * what WebGME's core finds, node by node, and must notice when the export says something else.
 */
describe('reading a WebGME project a second time, from its export', function () {
    var testFixture = require('../globals'),
        assert = require('assert'),
        path = require('path'),
        rawProject = require('../../src/common/rawProject'),
        metaLanguage = require('../../src/common/metaLanguage'),
        gmeConfig = testFixture.getGmeConfig(),
        logger = testFixture.logger.fork('rawProject'),
        storageUtils = testFixture.requirejs('common/storage/util'),
        storage,
        gmeAuth,
        imported,
        keys;

    this.timeout(60000);

    // As CheckWithLean describes a node for model.json.
    function describeAll(core, nodes) {
        var meta = {};
        nodes.forEach(function (node) {
            if (core.isMetaNode(node)) {
                meta[core.getPath(node)] = true;
            }
        });
        return nodes.filter(function (node) { return !meta[core.getPath(node)]; }).map(function (node) {
            var metaType = '';
            var attributes = {};
            var pointers = {};
            var sets = {};
            for (var current = core.getMetaType(node); current && !metaType; current = core.getBase(current)) {
                metaType = keys[core.getPath(current)] || '';
            }
            core.getAttributeNames(node).forEach(function (name) { attributes[name] = core.getAttribute(node, name); });
            core.getPointerNames(node).forEach(function (name) {
                if (name !== 'base') {
                    pointers[name] = core.getPointerPath(node, name);
                }
            });
            core.getSetNames(node).forEach(function (name) { sets[name] = core.getMemberPaths(node, name) || []; });
            return {id: core.getPath(node), guid: core.getGuid(node), metaType: metaType, attributes: attributes, pointers: pointers, sets: sets,
                children: core.getChildrenPaths(node).filter(function (id) { return !meta[id]; })};
        });
    }

    before(async function () {
        var Auth = require('webgme-engine/src/server/middleware/auth/memorygmeauth');
        gmeAuth = new Auth(null, gmeConfig);
        await gmeAuth.connect();
        storage = testFixture.getMemoryStorage(logger, gmeConfig, gmeAuth);
        await storage.openDatabase();
        imported = await testFixture.importProject(storage, {
            projectSeed: path.join(__dirname, '../../node_modules/webgme-engine/seeds/SignalFlowSystem.webgmex'),
            projectName: 'Reading', branchName: 'master', gmeConfig: gmeConfig, logger: logger
        });
        var core = imported.core;
        var root = imported.rootNode;
        var language = metaLanguage.buildLanguage(core, root);
        keys = {};
        Object.keys(language.concepts).forEach(function (metaPath) { keys[metaPath] = language.concepts[metaPath].key; });
        // A prototype with an inner pointer, a pointer out of it, a null pointer and a set; an instance of it, where the
        // inner pointer leads inside the instance and one child is changed; and an instance of the instance.
        var fco = core.getFCO(root);
        var outside = core.createNode({parent: root, base: fco});
        var proto = core.createNode({parent: root, base: fco});
        var first = core.createNode({parent: proto, base: fco});
        var second = core.createNode({parent: proto, base: fco});
        core.setAttribute(first, 'name', 'first');
        core.setPointer(first, 'next', second);
        core.setPointer(first, 'away', outside);
        core.setPointer(second, 'next', null);
        core.createSet(proto, 'Parts');
        core.addMember(proto, 'Parts', second);
        core.addMember(proto, 'Parts', outside);
        var instance = core.createNode({parent: root, base: proto});
        var changed = (await core.loadChildren(instance)).filter(function (child) {
            return core.getRelid(child) === core.getRelid(second);
        })[0];
        core.setAttribute(changed, 'name', 'changed');
        core.createNode({parent: root, base: instance});
        var persisted = core.persist(root);
        var commit = await imported.project.makeCommit('master', [imported.commitHash], persisted.rootHash, persisted.objects,
            'parts');
        imported.commitHash = commit.hash;
        imported.root = await core.loadRoot(persisted.rootHash);
        imported.outside = core.getRelid(outside);
        imported.instance = core.getPath(instance) + '/' + core.getRelid(first);
        imported.innerTarget = core.getPath(instance) + '/' + core.getRelid(second);
    });

    after(async function () {
        if (storage) {
            await storage.closeDatabase();
        }
    });

    async function readings() {
        var core = imported.core;
        var described = describeAll(core, await core.loadSubTree(imported.root));
        var exported = await storageUtils.getProjectJson(imported.project, {commitHash: imported.commitHash});
        return {described: described, exported: exported};
    }

    it('finds what WebGME finds: GUIDs, attributes, pointers in and out of instances, null, sets, children', async function () {
        var both = await readings();
        var second = rawProject.read(both.exported).describe('', keys);
        assert(both.described.length > 100);
        assert.deepStrictEqual(rawProject.compare(both.described, second), []);
        var inner = second.filter(function (record) { return record.id === imported.instance; })[0];
        assert.strictEqual(inner.pointers.next, imported.innerTarget);
    });

    it('notices an attribute, a pointer, a GUID and a child that the export changed', async function () {
        var both = await readings();
        function changed(edit) {
            var copy = JSON.parse(JSON.stringify(both.exported));
            assert(copy.objects.some(edit), 'the edit found nothing to change');
            return rawProject.compare(both.described, rawProject.read(copy).describe('', keys));
        }
        var renamed = changed(function (object) {
            if (object.atr && object.atr.name === 'first') {
                object.atr.name = 'renamed';
                return true;
            }
            return false;
        });
        var redirected = changed(function (object) {
            return Object.keys(object.ovr || {}).some(function (source) {
                if (object.ovr[source].away) {
                    object.ovr[source].away = object.ovr[source].next || '/1';
                    return true;
                }
                return false;
            });
        });
        var reguided = changed(function (object) {
            // The `_relguid` of the node named first: its GUID, and those of everything below it, change.
            if (object.atr && object.atr.name === 'first' && typeof object.atr._relguid === 'string') {
                object.atr._relguid = object.atr._relguid.replace(/^./, function (c) { return c === '0' ? '1' : '0'; });
                return true;
            }
            return false;
        });
        var dropped = changed(function (object) {
            // The root no longer holds the node that `away` leads to.
            if (object._id === both.exported.rootHash && object[imported.outside]) {
                delete object[imported.outside];
                return true;
            }
            return false;
        });
        assert.match(renamed.join('\n'), /attributes/);
        assert.match(redirected.join('\n'), /pointers/);
        assert.match(reguided.join('\n'), /GUID/);
        assert.match(dropped.join('\n'), /not found by the second reader/);
    });
});
