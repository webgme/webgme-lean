/*eslint-env node, mocha*/
/**
 * Pointers end to end (docs/lean-encoding.md#pointers): every pointer field is an Option, the raw
 * `_pointers` table records every pointer that has a target and `_nullPointers` every one set to null,
 * `_ptr_faithful_N` proves the typed fields agree with `_pointers`, and no META rule asks for a pointer to be set
 * (WebGME has no required pointer; a user writes `!= null` when one is needed). The path is the one CheckWithLean takes: language → Lean types → instances → Lean.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawn = require('child_process').spawn,
    leanFix = require('../../src/common/leanFix'),
    guids = require('./guids'),
    leanCheck = guids(require('../../src/common/leanCheck')),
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

function domainDSL() {
    return leanFix.generateDomainDSL({name: 'Pointers', rootType: 'Case',
        nodes: leanCheck.metamodelNodes(language)});
}

function typesOf() {
    var types = {};
    domainDSL().typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return types;
}

function program(withUnset, text) {
    var dsl = domainDSL();
    var types = typesOf();
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl),
        scopeType: 'Case',
        rootId: '/a',
        nodes: instances(withUnset),
        text: text || constraints,
        types: types
    });
}

var runs = 0;

function runLean(source) {
    var leanDir = path.join(__dirname, '../../lean');
    var filePath = path.join(os.tmpdir(), 'webgme-lean-pointers-' + process.pid + '-' + (runs += 1) + '.lean');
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
        assert.ok(built.source.indexOf('_pointers := [("ref", ⟨' + gid('/elsewhere/t') + '⟩)]') !== -1);
        assert.ok(/def n_a_r2 : Ref := \{[^}]*ref := none/.test(built.source));
        assert.ok(/def n_a_r1 : Ref := \{[^}]*ref := \(some n_a_t\)/.test(built.source));
        assert.ok(new RegExp('def n_a_s1 : Step := \\{[^}]*next := \\(some ⟨' + gid('/a/s2') + '⟩\\)').test(built.source));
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

    // WebGME has three pointer states: a target, null (set, no target) and unset. `== null` reads null
    // and unset alike (neither has a target); only `isSet` tells them apart.
    it('reads a null pointer like an unset one everywhere but in _nullPointers', function () {
        var asNull = program(false);
        var unset = instances(false);
        var built;
        delete unset[2].pointers.alt;
        assert.strictEqual(unset[2].id, '/a/r1');
        built = leanCheck.buildProgram({
            domainSource: leanFix.generateLeanTypes(domainDSL()), scopeType: 'Case', rootId: '/a', nodes: unset,
            text: constraints, types: typesOf()
        });
        assert.ok(asNull.source.indexOf('  _nullPointers := ["alt"]') !== -1);
        assert.strictEqual(asNull.source.replace('  _nullPointers := ["alt"]\n', ''), built.source);
        assert.ok(asNull.domainModule.indexOf('_nullPointers : List String := []') !== -1);
    });

    it('proves that every typed pointer field agrees with _pointers', function () {
        var built = program(true);
        assert.ok(/theorem _ptr_faithful_0 : ∀ n ∈ \(\[[^\]]*n_a_r1[^\]]*\] : List Ref\), \(n.ref.map fun t => t._id\) = _ptrExpect n.toFCO "ref"/.test(built.source));
        assert.ok(/n.next = n.toFCO._pointers.lookup "next" := by decide \+kernel/.test(built.source));
    });

    it('refuses a typed field that disagrees with _pointers, as a generator error', function () {
        var built = program(false);
        var dropped = built.source.replace(/(def n_a_r1 : Ref := \{[^}]*ref := )\(some n_a_t\)/, '$1none');
        var redirected = built.source.replace(new RegExp('(def n_a_s1 : Step := \\{[^}]*next := )\\(some ⟨' + gid('/a/s2') + '⟩\\)'),
            '$1(some ⟨' + gid('/a/s1') + '⟩)');
        needsLean.call(this);
        assert.notStrictEqual(dropped, built.source);
        assert.notStrictEqual(redirected, built.source);
        return Promise.all([runLean(dropped), runLean(redirected)]).then(function (results) {
            [dropped, redirected].forEach(function (source, at) {
                var result = results[at];
                var options = {source: source, text: constraints, nodes: instances(false), rootId: '/a',
                    ok: result.code === 0, finished: true, exitCode: result.code, log: result.output};
                var report = leanCheck.theoremResults(options);
                assert.notStrictEqual(result.code, 0);
                assert.strictEqual(report.status, 'error');
                assert.match(report.error, /does not match the pointer recorded in its _pointers/);
            });
        });
    });

    it('tells a null pointer from an unset one with isSet', function () {
        var text = 'constraintset P for Case\n' +
            'constraint NullAltIsSet [error]\nexists r in Ref: isSet(r->alt) and r->alt == null\n' +
            'constraint EveryAltIsSet [error]\nforall r in Ref: isSet(r->alt)\n' +
            'constraint EveryRefIsSet [error]\nforall r in Ref: isSet(r->ref)';
        var built = program(false, text);
        assert.strictEqual(built.ok, true, built.error);
        needsLean.call(this);
        return runLean(built.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.doesNotMatch(result.output, /NullAltIsSet checkedModel\n+is false/);
            assert.doesNotMatch(result.output, /EveryRefIsSet checkedModel\n+is false/);
            assert.match(result.output, /EveryAltIsSet checkedModel\n+is false/);
            assert.doesNotMatch(result.output, /_ptr_faithful/);
        });
    });

    it('takes one pointer in isSet', function () {
        var built = program(false, 'constraintset P for Case\nconstraint C [error]\nforall r in Ref: isSet(r)');
        assert.strictEqual(built.ok, false);
        assert.match(built.error, /isSet takes one pointer, as in isSet\(x->p\)/);
    });

    it('refuses to order a value read through a pointer', function () {
        var built = program(false, 'constraintset P for Case\nconstraint C [error]\n' +
            'forall r in Ref: r->ref.label < "Z"');
        assert.strictEqual(built.ok, false);
        assert.match(built.error, /cannot order a value read through a pointer/);
    });
});

// A node's id in Lean: the GUID that test/common/guids.js gives its path.
function gid(nodePath) {
    return '0x' + guids.guidOf(nodePath).replace(/-/g, '');
}
