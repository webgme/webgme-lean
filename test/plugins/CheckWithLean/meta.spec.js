/*eslint-env node, mocha*/
/**
 * The META check (lean/WebGMELean/Metamodel.lean) against WebGME's own (metarules.checkNode): a project built with WebGME's
 * core, with every kind of META rule and a model that breaks each, checked by the plugin. Every element must be broken for
 * the plugin exactly when it is for WebGME, with the violations WebGME names.
 */
describe('CheckWithLean META check, against WebGME\'s', function () {
    var testFixture = require('../../globals'),
        assert = require('assert'),
        AdmZip = require('adm-zip'),
        gmeConfig = testFixture.getGmeConfig(),
        WebGME = testFixture.WebGME,
        Core = WebGME.requirejs('common/core/coreQ'),
        metarules = WebGME.requirejs('common/core/users/metarules'),
        Auth = require('webgme-engine/src/server/middleware/auth/memorygmeauth'),
        Memory = require('webgme-engine/src/server/storage/memory'),
        Storage = require('webgme-engine/src/server/storage/safestorage'),
        PluginCliManager = require('webgme-engine/src/plugin/climanager'),
        quiet = function () {},
        logger = {debug: quiet, info: quiet, log: quiet, warn: quiet, error: console.error},
        project,
        core,
        commitHash,
        rootHash,
        paths = {},
        manager;

    logger.fork = function () { return logger; };
    logger.forkWithOptions = logger.fork;
    this.timeout(600000);

    before(async function () {
        var auth = new Auth(null, gmeConfig);
        var storage;
        await auth.connect();
        storage = new Storage(new Memory(logger, gmeConfig), logger, gmeConfig, auth);
        await storage.openDatabase();
        project = await storage.createProject({projectName: 'MetaCheck', username: gmeConfig.authentication.guestAccount});
        project.setUser(gmeConfig.authentication.guestAccount);
        core = new Core(project, {globConf: gmeConfig, logger: logger});

        var root = core.createNode({});
        var fco = core.createNode({parent: root, guid: 'cd891e7b-e2ea-e929-f6cd-9faf4f1fc045'});
        core.setAttribute(fco, 'name', 'FCO');
        core.setAttributeMeta(fco, 'name', {type: 'string'});
        core.addMember(root, 'MetaAspectSet', fco);
        function concept(name, base) {
            var node = core.createNode({parent: root, base: base || fco});
            core.setAttribute(node, 'name', name);
            core.addMember(root, 'MetaAspectSet', node);
            return node;
        }
        var part = concept('Part');
        var big = concept('Big', part);
        var tag = concept('Tag');
        var tagged = concept('Tagged');
        var link = concept('Link');
        var group = concept('Group');
        var box = concept('Box');
        var other = concept('Other');
        core.addMixin(tagged, core.getPath(tag));
        core.setAttributeMeta(part, 'size', {type: 'integer', min: 0, max: 10});
        core.setAttributeMeta(part, 'ratio', {type: 'float', max: 1.5});
        core.setAttributeMeta(part, 'code', {type: 'string', regexp: '^[A-Z]{2,3}$'});
        core.setAttributeMeta(part, 'kind', {type: 'string', enum: ['a', 'b']});
        core.setAttributeMeta(part, 'on', {type: 'boolean'});
        core.setAttributeMeta(part, 'locked', {type: 'string', readonly: true});
        core.setAttribute(part, 'locked', 'fixed');
        // A pointer to a Part; a Tag adds the Other as a target of the same pointer (mixins add targets).
        core.setPointerMetaLimits(link, 'to', 0, 1);
        core.setPointerMetaTarget(link, 'to', part, -1, 1);
        core.addMixin(link, core.getPath(tag));
        core.setPointerMetaLimits(tag, 'to', 0, 1);
        core.setPointerMetaTarget(tag, 'to', other, -1, 1);
        // A pointer declared without targets: no target is valid.
        core.setPointerMetaLimits(link, 'nowhere', 0, 1);
        // A set of Parts, at most one Big.
        core.setPointerMetaLimits(group, 'members', 0, -1);
        core.setPointerMetaTarget(group, 'members', part, -1, -1);
        core.setPointerMetaTarget(group, 'members', big, -1, 1);
        // A Box holds one or two Parts, Links, Groups, Tags (so Tagged), Boxes.
        core.setChildMeta(box, part, 1, 2);
        [link, group, tag, box].forEach(function (child) {
            core.setChildMeta(box, child, -1, -1);
        });

        function make(parent, base, name, attributes) {
            var node = core.createNode({parent: parent, base: base});
            core.setAttribute(node, 'name', name);
            Object.keys(attributes || {}).forEach(function (key) {
                core.setAttribute(node, key, attributes[key]);
            });
            return node;
        }
        // Meets the META.
        var good = make(root, box, 'Good');
        var p = make(good, part, 'p', {size: 3, ratio: 1.25, code: 'AB', kind: 'a', on: true});
        var b = make(good, big, 'b', {size: '7'});
        make(good, tagged, 'x');
        var l = make(good, link, 'l');
        core.setPointer(l, 'to', b);
        var g = make(good, group, 'g');
        core.addMember(g, 'members', p);
        core.addMember(g, 'members', b);
        var outsideOther = make(root, other, 'faraway');
        var l2 = make(good, link, 'l2');
        core.setPointer(l2, 'to', outsideOther);
        // Breaks it in every way.
        var bad = make(root, box, 'Bad');
        var q = make(bad, part, 'q', {size: 11, ratio: 'x', code: 'abc', kind: 'c', on: 'yes', locked: 'mine', extra: 1});
        var c = make(bad, big, 'c', {size: 2.5});
        var d = make(bad, big, 'd', {code: 'ABCD'});
        make(bad, other, 'o');
        var m = make(bad, link, 'm');
        core.setPointer(m, 'to', make(root, tagged, 'farTagged'));
        core.setPointer(m, 'nowhere', q);
        core.setPointer(m, 'stray', q);
        var h = make(bad, group, 'h');
        core.addMember(h, 'members', c);
        core.addMember(h, 'members', d);
        core.addMember(h, 'members', m);
        core.createSet(q, 'bag');
        core.addMember(q, 'bag', c);
        var inner = make(bad, box, 'inner');
        paths = {good: core.getPath(good), bad: core.getPath(bad), inner: core.getPath(inner), q: core.getPath(q),
            c: core.getPath(c), m: core.getPath(m), h: core.getPath(h)};
        var persisted = core.persist(root);
        var commit = await project.makeCommit(null, [], persisted.rootHash, persisted.objects, 'META check test');
        commitHash = commit.hash;
        rootHash = persisted.rootHash;
        await project.createBranch('master', commitHash);
        manager = new PluginCliManager(project, logger, gmeConfig);
    });

    async function check(modelPath) {
        var result = await new Promise(function (resolve) {
            manager.executePlugin('CheckWithLean', {scope: '', text: '', recordFolder: true}, {project: project,
                commitHash: commitHash, branchName: 'master', activeNode: modelPath, activeSelection: []}, function (err, out) {
                resolve(out || {error: String(err)});
            });
        });
        var evidence = JSON.parse(require('./record').record(result)['evidence.json']);
        var root = await core.loadRoot(rootHash);
        var top = await core.loadByPath(root, modelPath);
        var nodes = [top].concat(await core.loadSubTree(top)).filter(function (node, i, all) { return all.indexOf(node) === i; });
        var webgme = {};
        for (var i = 0; i < nodes.length; i += 1) {
            webgme[core.getPath(nodes[i])] = (await metarules.checkNode(core, nodes[i])).messages;
        }
        var ours = {};
        evidence.theorems.filter(function (theorem) { return theorem.kind === 'meta'; }).forEach(function (theorem) {
            ours[theorem.node] = theorem;
        });
        return {webgme: webgme, ours: ours, evidence: evidence};
    }

    it('finds no violation where WebGME finds none, each proved', async function () {
        var out = await check(paths.good);
        Object.keys(out.webgme).forEach(function (nodePath) {
            assert.deepStrictEqual(out.webgme[nodePath], [], nodePath);
            assert.strictEqual(out.ours[nodePath].status, 'proved', nodePath + ' ' + JSON.stringify(out.ours[nodePath]));
        });
    });

    it('finds the violations WebGME finds, and only those', async function () {
        var out = await check(paths.bad);
        Object.keys(out.webgme).forEach(function (nodePath) {
            var theirs = out.webgme[nodePath].slice().sort();
            var ours = (out.ours[nodePath].violations || []).slice().sort();
            assert.deepStrictEqual(ours.length, theirs.length, nodePath + '\nours: ' + JSON.stringify(ours) + '\nWebGME: ' +
                JSON.stringify(theirs));
            assert.strictEqual(out.ours[nodePath].status, theirs.length ? 'failed' : 'proved', nodePath);
        });
        // The ones each part of the definition is about.
        var said = function (nodePath) { return out.ours[nodePath].violations.join('\n'); };
        assert.match(said(paths.q), /Attribute "size" has invalid value "11"/);
        assert.match(said(paths.q), /Attribute "code" has invalid value "abc"/);
        assert.match(said(paths.q), /Attribute "kind" has invalid value "c"/);
        assert.match(said(paths.q), /Attribute "on" has invalid value "yes"/);
        assert.match(said(paths.q), /Attribute "ratio" has invalid value "x"/);
        assert.match(said(paths.q), /Read-only attribute "locked"/);
        assert.match(said(paths.q), /Illegal attribute "extra"/);
        assert.match(said(paths.q), /Illegal set "bag"/);
        assert.match(said(paths.c), /Attribute "size" has invalid value "2.5"/);
        assert.match(said(paths.m), /Illegal node "farTagged" .* as "to" target/);
        assert.match(said(paths.m), /Illegal node "q" .* as "nowhere" target/);
        assert.match(said(paths.m), /Illegal pointer "stray"/);
        assert.match(said(paths.h), /Illegal node "m" .* among "members"-members/);
        assert.match(said(paths.h), /More "members"-members \(Big\) than allowed - there can only be 1 but 2 found/);
        assert.match(said(paths.bad), /More children \(Part\) than allowed - there can only be 2 but 3 found/);
        assert.match(said(paths.bad), /Illegal node "o" .* among children/);
        assert.match(said(paths.inner), /Fewer children \(Part\) than needed - there should be 1 but only 0 found/);
        // The theorems are claims of the recheck folder, with no axiom beyond the standard ones.
        assert.ok(Object.keys(out.ours).every(function (nodePath) {
            return out.ours[nodePath].status === 'proved' || out.ours[nodePath].refutedBy === out.ours[nodePath].name;
        }));
    });

    // The plugin is run in this process, so it uses the same leanRun: one command of its run is made to end as a
    // time limit ends it.
    describe('the folder of a run', function () {
        var fs = require('fs'),
            path = require('path'),
            leanRun = WebGME.requirejs('webgme-lean/leanRun'),
            runs = path.join(leanRun.leanDirectory(), 'Generated', 'runs'),
            startRun = leanRun.startRun;

        afterEach(function () {
            leanRun.startRun = startRun;
            delete gmeConfig.plugin.CheckWithLean;
        });

        // One command, Meta, the last, is made to end as a time limit ends it; returns the run's folder.
        function stopAtMeta() {
            var made = {};
            leanRun.startRun = function (leanDir, limits) {
                var run = startRun(leanDir, limits);
                var lean = run.lean;
                made.dir = run.dir;
                run.lean = function (name, options) {
                    // Meta is the last command: the verdicts of the rules are in by then.
                    return lean(name, name === 'Meta' ? Object.assign({}, options, {timeoutMs: 1}) : options);
                };
                return run;
            };
            return made;
        }

        async function run() {
            return new Promise(function (resolve) {
                manager.executePlugin('CheckWithLean', {scope: '', text: ''}, {project: project, commitHash: commitHash,
                    branchName: 'master', activeNode: paths.good, activeSelection: []}, function (err, out) {
                    resolve(out || {error: String(err)});
                });
            });
        }

        it('is gone after a check, and nothing is put in WebGME\'s blob storage', async function () {
            var before = fs.existsSync(runs) ? fs.readdirSync(runs) : [];
            var result = await run();
            assert.deepStrictEqual(result.artifacts, [], 'no artifact');
            assert.deepStrictEqual(fs.readdirSync(runs), before);
        });

        it('stays on the server when Lean does not finish, with what Lean was given and its logs, and the user is told',
            async function () {
                var made = stopAtMeta();
                var result = await run();
                assert.deepStrictEqual(result.artifacts, [], JSON.stringify(result.messages));
                assert.ok(result.messages.some(function (item) {
                    return item.message.indexOf(made.dir) !== -1 && /for a day/.test(item.message);
                }), JSON.stringify(result.messages));
                assert.ok(fs.existsSync(path.join(made.dir, 'Generated', 'Meta.lean')));
                assert.ok(fs.readdirSync(path.join(made.dir, 'logs')).some(function (name) { return /-Meta\.log$/.test(name); }));
                fs.rmSync(made.dir, {recursive: true, force: true});
            });

        it('with keepRunRecords, gives the run record as an artifact, and the error log when Lean does not finish',
            async function () {
                gmeConfig.plugin.CheckWithLean = {keepRunRecords: true};
                var done = await run();
                assert.strictEqual(done.artifacts.length, 1, 'only the run record');
                var folder = stopAtMeta();
                var result = await run();
                folder = folder.dir;
                assert.strictEqual(result.artifacts.length, 2, JSON.stringify(result.messages));
                var record = await manager.blobClient.getMetadata(result.artifacts[0]);
                var log = await manager.blobClient.getMetadata(result.artifacts[1]);
                assert.strictEqual(record.name, 'lean-check.zip');
                assert.strictEqual(log.name, 'lean-error-log.zip');
                var zip = new AdmZip(Buffer.from(await manager.blobClient.getObject(result.artifacts[1])));
                var names = zip.getEntries().map(function (entry) { return entry.entryName; });
                assert.ok(names.indexOf('Generated/Check.lean') !== -1 && names.indexOf('Generated/Meta.lean') !== -1, names.join(' '));
                var metaLog = names.filter(function (name) { return /^logs\/\d+-Meta\.log$/.test(name); })[0];
                assert.ok(metaLog, names.join(' '));
                assert.match(zip.readAsText(metaLog), /exit: stopped \(time limit or signal\)/);
                assert.ok(result.messages.some(function (item) { return /lean-error-log\.zip/.test(item.message); }));
                assert.strictEqual(fs.existsSync(folder), false, 'the folder is removed once the log is saved');
            });
    });
});
