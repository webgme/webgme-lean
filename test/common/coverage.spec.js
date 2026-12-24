/*eslint-env node, mocha*/
/**
 * Coverage rules on a small metamodel of its own (docs/lean-encoding.md#coverage): `one`,
 * `descendants(T, m)`, sets that hold several concepts, constraintsOnly, and the step from a rule
 * checked on one model to the theorems in lean/WebGMELean/Coverage.lean.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    metaLanguage = require('../../src/common/metaLanguage');

var LEAN_DIR = path.join(__dirname, '../../lean');

function concept(pathOf, name, extra) {
    return Object.assign({
        path: pathOf, guid: name.toLowerCase() + '-guid', name: name, fullyQualifiedName: name,
        isAbstract: false, base: pathOf === '/1' ? null : '/1', mixins: [],
        attributes: {name: {type: 'string', own: pathOf === '/1'}}, pointers: {}, sets: {}, children: null
    }, extra);
}

function targets(paths, max) {
    return {own: true, min: 0, max: max, targets: paths.map(function (target) {
        return {path: target, name: null, guid: null, min: 0, max: max};
    })};
}

// A Plant holds Areas and crew. An Area holds Alarms. An Alarm is handled by a Person or a Robot.
var language = metaLanguage.withKeys({
    root: {path: '', name: 'ROOT'},
    concepts: {
        '/1': concept('/1', 'FCO'),
        '/p': concept('/p', 'Person'),
        '/r': concept('/r', 'Robot'),
        '/l': concept('/l', 'Lamp'),
        '/a': concept('/a', 'Alarm', {sets: {handledBy: targets(['/p', '/r'], null)}}),
        '/z': concept('/z', 'Area', {children: targets(['/a', '/l'], null)}),
        '/m': concept('/m', 'Plant', {children: targets(['/z', '/p', '/r', '/l'], null)})
    }
});

// Areas north (alarms fire, gas) and south (alarm fire); crew ann (Person) and bot (Robot).
function plant(handlers, lamps) {
    function node(id, name, metaType, children, sets) {
        return {id: id, name: name, metaType: metaType, attributes: {}, pointers: {}, sets: sets || {},
            children: children || []};
    }
    function alarm(id, name) {
        return node(id, name, 'Alarm', [], {handledBy: handlers[id] || []});
    }
    var extra = (lamps || []).map(function (id) { return node(id, 'lamp', 'Lamp'); });
    return [
        node('/x', 'plant', 'Plant', ['/x/n', '/x/s', '/x/ann', '/x/bot'].concat(lamps || [])),
        node('/x/n', 'north', 'Area', ['/x/n/f', '/x/n/g']),
        alarm('/x/n/f', 'fire'), alarm('/x/n/g', 'gas'),
        node('/x/s', 'south', 'Area', ['/x/s/f']), alarm('/x/s/f', 'fire'),
        node('/x/ann', 'ann', 'Person'), node('/x/bot', 'bot', 'Robot')
    ].concat(extra);
}

var HANDLED = 'forall a in descendants(Alarm): (exists p in descendants(Person): p in a[handledBy]) or ' +
    '(exists r in descendants(Robot): r in a[handledBy])';
var ALL = {'/x/n/f': ['/x/ann'], '/x/n/g': ['/x/ann', '/x/bot'], '/x/s/f': ['/x/bot']};

function build(nodes, rule, options, meta) {
    var dsl = leanFix.generateDomainDSL({name: 'Plant', rootType: 'Plant', nodes: leanCheck.metamodelNodes(meta || language)});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram(Object.assign({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Plant', types: types, nodes: nodes, rootId: '/x',
        text: 'constraintset Plant for Plant\nconstraint Rule [error]\n' + rule
    }, options));
}

function lean(source) {
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'coverage-'));
    var file = path.join(dir, 'model.lean');
    fs.writeFileSync(file, source);
    var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    fs.rmSync(dir, {recursive: true});
    return {code: run.status, output: run.stdout + run.stderr};
}

// 'proved', or the ids of the nodes that break the rule.
function check(nodes, rule, options, meta) {
    var program = build(nodes, rule, options, meta);
    assert.strictEqual(program.ok, true, program.error);
    var run = lean(program.source);
    var results = leanCheck.theoremResults({
        source: program.source, log: run.output, nodes: nodes, rootId: '/x', finished: true, exitCode: run.code,
        text: 'constraintset Plant for Plant\nconstraint Rule [error]\n' + rule
    });
    assert.strictEqual(results.error, '', results.error);
    results.theorems.filter(function (item) { return item.kind === 'generator'; }).forEach(function (item) {
        assert.strictEqual(item.status, 'proved', item.name);
    });
    var result = results.theorems.filter(function (item) { return item.name === 'Rule_holds'; })[0];
    return result.status === 'proved' ? 'proved' : result.brokenBy.map(function (item) { return item.id; }).sort();
}

describe('coverage (docs/lean-encoding.md#coverage)', function () {
    this.timeout(60000);

    it('ranges over a concept and the concepts that extend it', function () {
        var sub = JSON.parse(JSON.stringify(language));
        sub.concepts['/s'] = Object.assign(concept('/s', 'Surgeon'), {base: '/p', key: 'Surgeon'});
        sub.concepts['/m'].children.targets.push({path: '/s', name: 'Surgeon', key: 'Surgeon', min: 0, max: null});
        var nodes = plant(ALL);
        nodes[0].children.push('/x/sue');
        nodes.push({id: '/x/sue', name: 'sue', metaType: 'Surgeon', attributes: {}, pointers: {}, sets: {}, children: []});
        assert.strictEqual(check(nodes, 'forall p in Person: p.name != ""', null, sub), 'proved');
        assert.deepStrictEqual(check(nodes, 'forall p in Person: p.name != "sue"', null, sub), ['/x/sue']);
    });

    it('accepts a metamodel where every concept may hold children', function () {
        var full = JSON.parse(JSON.stringify(language));
        Object.keys(full.concepts).forEach(function (path) {
            full.concepts[path].children = full.concepts[path].children || JSON.parse(JSON.stringify(full.concepts['/z'].children));
        });
        assert.strictEqual(check(plant(ALL), HANDLED, null, full), 'proved');
    });

    it('checks a node with hundreds of children', function () {
        var lamps = Array.from({length: 200}, function (_, i) { return '/x/lamp' + i; });
        assert.strictEqual(check(plant(ALL, lamps), HANDLED), 'proved');
    });

    before(function () {
        var built = spawnSync('lake', ['build', 'WebGMELean.Coverage'], {cwd: LEAN_DIR, encoding: 'utf8'});
        if (built.error) {
            this.skip();
        }
        assert.strictEqual(built.status, 0, built.stdout + built.stderr);
    });

    it('finds a node in a set that may hold several concepts', function () {
        assert.strictEqual(check(plant(ALL), HANDLED), 'proved');
        assert.deepStrictEqual(check(plant({'/x/n/f': ['/x/bot']}), HANDLED), ['/x/n/g', '/x/s/f']);
    });

    it('looks below a node, and names the inner element that fails', function () {
        var rule = 'forall z in descendants(Area): forall a in descendants(Alarm, z): a.name == "fire"';
        assert.deepStrictEqual(check(plant(ALL), rule), ['/x/n/g']);
        assert.strictEqual(check(plant(ALL), rule.replace('Area):', 'Area) where z.name == "south":')), 'proved');
        assert.strictEqual(check(plant(ALL), 'forall z in descendants(Area): count(descendants(Alarm, z)) >= 1'), 'proved');
    });

    it('tells exactly one from none and from two', function () {
        var rule = 'forall a in descendants(Alarm): one z in descendants(Area): ' +
            'exists b in descendants(Alarm, z): b.name == a.name';
        assert.deepStrictEqual(check(plant(ALL), rule), ['/x/n/f', '/x/s/f']);
        assert.strictEqual(check(plant(ALL), 'one p in descendants(Person): p.name == "ann"'), 'proved');
        assert.deepStrictEqual(check(plant(ALL), 'one p in descendants(Person): p.name == "bob"'), []);
    });

    it('carries the general theorem over to a model that passes', function () {
        var program = build(plant(ALL), HANDLED);
        var run = lean(program.source.replace(/^/, 'import WebGMELean.Coverage\n').replace(/\nend \S+\n$/, [
            '',
            '-- Removing the robot leaves unhandled exactly the alarms that it alone handles.',
            'def crew : List (Person ⊕ Robot) :=',
            '  (_Descendants.descendants (node := Person) checkedModel).map .inl ++',
            '    (_Descendants.descendants (node := Robot) checkedModel).map .inr',
            'def Handles : Alarm → Person ⊕ Robot → Prop := WebGMELean.Covered.either',
            '  (fun a p => p._id ∈ a.handledBy.map fun e => e._id) (fun a r => r._id ∈ a.handledBy.map fun e => e._id)',
            'theorem robot_removed (a : Alarm) (a_in : a ∈ _Descendants.descendants (node := Alarm) checkedModel) :',
            '    (¬ ∃ c ∈ crew, c ≠ .inr n_x_bot ∧ Handles a c) ↔',
            '      WebGMELean.OnlyCover crew Handles (.inr n_x_bot) a :=',
            '  (WebGMELean.Covered.of_or.mp Rule_holds).without_iff (.inr n_x_bot) a_in',
            '#print axioms robot_removed',
            '$&'
        ].join('\n')));
        assert.strictEqual(run.code, 0, run.output);
        assert.ok(run.output.indexOf('sorryAx') === -1, run.output);
    });

    describe('constraintsOnly', function () {
        var only = {constraintsOnly: true};

        it('reaches the same verdict from the nodes the rule can read', function () {
            var nodes = plant(ALL, ['/x/l1', '/x/l2']);
            assert.strictEqual(check(nodes, HANDLED, only), 'proved');
            assert.deepStrictEqual(check(plant({'/x/n/f': ['/x/bot']}, ['/x/l1']), HANDLED, only), ['/x/n/g', '/x/s/f']);
            assert.strictEqual(build(nodes, HANDLED, only).nodeCount, 8);
            assert.strictEqual(build(nodes, HANDLED).nodeCount, 10);
        });

        it('generates the same input when only other nodes change, so a result can be reused', function () {
            assert.strictEqual(build(plant(ALL, ['/x/l1']), HANDLED, only).modelModule,
                build(plant(ALL), HANDLED, only).modelModule);
        });

        it('keeps what a kept node holds in a set, though the rule does not name its concept', function () {
            var rule = 'forall a in descendants(Alarm): count(a[handledBy]) >= 1';
            assert.strictEqual(check(plant(ALL), rule, only), 'proved');
        });

        it('refuses a rule that reads child lists', function () {
            assert.match(build(plant(ALL), 'forall z in descendants(Area): not isEmpty(z.children)', only).error,
                /needs the whole model/);
        });
    });

    it('explains a name it does not know', function () {
        assert.match(build(plant(ALL), 'forall a in descendants(Alarm, y): a.name != ""').error, /Unknown name "y"/);
    });

    it('is accepted by the editor', function () {
        var server = metaLanguage.createLanguageServer(language);
        var head = 'constraintset Plant for Plant\nconstraint Rule [error]\n';
        assert.deepStrictEqual(server.validate(head + HANDLED), []);
        assert.match(server.validate(head + 'one p in descendants(Persn): p.name == "ann"')[0].message, /Persn/);
    });
});
