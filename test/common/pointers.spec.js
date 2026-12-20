/*eslint-env node, mocha*/
/**
 * Pointers end to end (docs/lean-encoding.md#pointers): every pointer field is an Option, the raw
 * `_pointers` table records every pointer that is set, and no META rule asks for a pointer to be set
 * (WebGME has no required pointer; a user writes `!= null` when one is needed). The path is the one CheckWithLean takes: language → Lean types → instances → Lean.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawn = require('child_process').spawn,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('../../src/common/leanCheck'),
    metaLanguage = require('../../src/common/metaLanguage');

function ref(pathOf, min, max) {
    return {path: pathOf, name: null, guid: null, min: min, max: max};
}

function concept(pathOf, name, base, extra) {
    var result = {
        path: pathOf,
        guid: name.toLowerCase() + '-guid',
        name: name,
        fullyQualifiedName: name,
        isAbstract: false,
        base: base,
        mixins: [],
        attributes: {name: {type: 'string', own: base === null}},
        pointers: {},
        sets: {},
        children: null
    };
    Object.keys(extra || {}).forEach(function (key) {
        result[key] = extra[key];
    });
    return result;
}

// A Case holds Targets, Refs and Steps. A Ref must point at a Target (ref) and may point at another
// (alt). A Step may point at the next Step, which leads back to Step, so it holds an id.
var language = metaLanguage.withKeys({
    root: {path: '', name: 'ROOT'},
    concepts: {
        '/1': concept('/1', 'FCO', null),
        '/t': concept('/t', 'Target', '/1', {attributes: {label: {type: 'string', own: true}}}),
        '/r': concept('/r', 'Ref', '/1', {
            pointers: {
                ref: {own: true, min: 1, max: 1, targets: [ref('/t', 0, 1)]},
                alt: {own: true, min: 0, max: 1, targets: [ref('/t', 0, 1)]}
            }
        }),
        '/s': concept('/s', 'Step', '/1', {
            pointers: {next: {own: true, min: 0, max: 1, targets: [ref('/s', 0, 1)]}}
        }),
        '/c': concept('/c', 'Case', '/1', {
            children: {min: null, max: null, targets: [ref('/t', 0, null), ref('/r', 0, null), ref('/s', 0, null)]}
        })
    }
});

function node(id, metaType, extra) {
    var result = {id: id, name: id.split('/').pop(), metaType: metaType, attributes: {}, pointers: {},
        sets: {}, children: []};
    Object.keys(extra || {}).forEach(function (key) {
        result[key] = extra[key];
    });
    return result;
}

// r1 points inside the case, r2 at a node outside it, r3 nowhere (when `withUnset`).
function instances(withUnset) {
    var nodes = [
        node('/a', 'Case', {children: ['/a/t', '/a/r1', '/a/r2', '/a/s1', '/a/s2']}),
        node('/a/t', 'Target', {attributes: {label: 'T'}}),
        node('/a/r1', 'Ref', {pointers: {ref: '/a/t', alt: null}}),
        node('/a/r2', 'Ref', {pointers: {ref: '/elsewhere/t'}}),
        node('/a/s1', 'Step', {pointers: {next: '/a/s2'}}),
        node('/a/s2', 'Step', {pointers: {next: '/a/s1'}})
    ];
    if (withUnset) {
        nodes[0].children.push('/a/r3');
        nodes.push(node('/a/r3', 'Ref'));
    }
    return nodes;
}

var constraints = [
    'constraintset Pointers for Case',
    'constraint EveryRefIsSet [error]',
    'forall r in Ref: r->ref != null',
    'constraint NoAlternatives [error]',
    'forall r in Ref: r->alt == null',
    'constraint SomeRefReachesT [error]',
    'exists r in Ref: r->ref.label == "T"',
    'constraint NoRefReachesU [error]',
    'forall r in Ref: r->ref.label != "U"',
    'constraint NoRefReachesOther [error]',
    'forall r in Ref: r->ref.name != "other" and (exists q in Ref: q->ref.name == "t")'
].join('\n');

function program(withUnset, text) {
    var dsl = leanFix.generateDomainDSL({name: 'Pointers', rootType: 'Case',
        nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl),
        scopeType: 'Case',
        rootId: '/a',
        nodes: instances(withUnset),
        text: text || constraints,
        types: types
    });
}

function runLean(source) {
    var leanDir = path.join(__dirname, '../../lean');
    var filePath = path.join(os.tmpdir(), 'webgme-lean-pointers-' + process.pid + '.lean');
    fs.writeFileSync(filePath, source);
    return new Promise(function (resolve) {
        var proc = spawn('lake', ['env', 'lean', filePath], {cwd: leanDir});
        var output = '';
        proc.stdout.on('data', function (chunk) { output += chunk; });
        proc.stderr.on('data', function (chunk) { output += chunk; });
        proc.on('error', function (err) { resolve({code: 127, output: err.message}); });
        proc.on('close', function (code) {
            fs.unlinkSync(filePath);
            resolve({code: code, output: output});
        });
    });
}

describe('pointers (docs/lean-encoding.md#pointers)', function () {
    this.timeout(120000);

    function needsLean() {
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
    }

    it('builds nodes whose pointers are unset or leave the model', function () {
        var built = program(true);
        assert.strictEqual(built.ok, true, built.error);
        assert.ok(built.domainModule.indexOf('ref : Option Target') !== -1);
        assert.ok(built.domainModule.indexOf('next : Option _NodeId') !== -1);
        assert.strictEqual(built.domainModule.indexOf('_required'), -1);
        assert.ok(built.source.indexOf('_pointers := [("ref", ⟨0x2f656c736577686572652f74⟩)]') !== -1);
        assert.ok(/def n_a_r2 : Ref := \{[^}]*ref := none/.test(built.source));
        assert.ok(/def n_a_r1 : Ref := \{[^}]*ref := \(some n_a_t\)/.test(built.source));
        assert.ok(/def n_a_s1 : Step := \{[^}]*next := \(some ⟨0x2f612f7332⟩\)/.test(built.source));
        assert.ok(built.source.indexOf('_pointers.any fun p => p.1 == "ref"') !== -1);
        assert.ok(built.source.indexOf('.map fun _t => _t.label') !== -1);
    });

    it('accepts the model in Lean when every pointer the constraint asks for is set, inside the model or not', function () {
        var built = program(false);
        needsLean.call(this);
        return runLean(built.source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('rejects an unset pointer through the user\'s != null, not through a META rule', function () {
        var built = program(true);
        needsLean.call(this);
        return runLean(built.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.doesNotMatch(result.output, /_required/);
            assert.match(result.output, /EveryRefIsSet checkedModel\n+is false/);
        });
    });

    it('reads a target outside the model as absent when reading through the pointer', function () {
        var built = program(false, 'constraintset P for Case\nconstraint AllReachT [error]\n' +
            'forall r in Ref: r->ref.label == "T"');
        needsLean.call(this);
        return runLean(built.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /AllReachT checkedModel\n+is false/);
        });
    });

    it('says why nothing can be read through a pointer that holds no value of one concept', function () {
        var built = program(false, 'constraintset P for Case\nconstraint C [error]\nforall s in Step: s->next.name != "x"');
        assert.strictEqual(built.ok, false);
        assert.match(built.error, /through the pointer next of Step yet, because it can lead back to Step/);
    });

    it('refuses to order a value read through a pointer', function () {
        var built = program(false, 'constraintset P for Case\nconstraint C [error]\n' +
            'forall r in Ref: r->ref.label < "Z"');
        assert.strictEqual(built.ok, false);
        assert.match(built.error, /cannot order a value read through a pointer/);
    });
});
