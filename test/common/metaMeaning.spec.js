/*eslint-env node, mocha*/
/**
 * What the META rules mean (lean/WebGMELean/Metamodel.lean): for every node, the verdict of its generated META rules must
 * be derived from `nodeOk` on the model as WebGME reports it (leanCheck.metaMeaningModule). Here the verdicts come from Lean
 * itself, on a model that meets the META and on one that breaks it in several ways; and a META table that says something
 * else than the language must be refused.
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

function target(pathOf, min, max) {
    return {path: pathOf, name: null, guid: null, min: min, max: max};
}

// A Box holds one or two Parts (a Big is a Part), Links, Groups and things tagged by the mixin Tag; at most six children.
// A Link points to a Part. A Group holds one or two members, at most one of them Big.
var language = metaLanguage.withKeys({
    root: {path: '', name: 'ROOT'},
    concepts: {
        '/1': concept('/1', 'FCO'),
        '/p': concept('/p', 'Part'),
        '/b': concept('/b', 'Big', {base: '/p'}),
        '/t': concept('/t', 'Tag'),
        '/x': concept('/x', 'Tagged', {mixins: [{path: '/t', name: 'Tag', guid: 'tag-guid'}]}),
        '/l': concept('/l', 'Link', {pointers: {to: {own: true, min: 0, max: 1, targets: [target('/p', 0, 1)]}}}),
        '/g': concept('/g', 'Group', {sets: {members: {own: true, min: 1, max: 2,
            targets: [target('/p', null, null), target('/b', null, 1)]}}}),
        '/c': concept('/c', 'Box', {children: {min: null, max: 6, targets: [target('/p', 1, 2), target('/l', 0, null),
            target('/g', 0, null), target('/t', 0, null)]}})
    }
});

function node(id, metaType, extra) {
    return Object.assign({id: id, name: id.split('/').pop(), metaType: metaType, attributes: {}, sets: {},
        pointers: {}, children: []}, extra);
}

function box(inside) {
    return [node('/a', 'Box', {children: inside.map(function (item) { return item.id; })})].concat(inside);
}

// Meets the META: the Tagged child is allowed through its mixin only.
var GOOD = box([node('/a/p', 'Part'), node('/a/b', 'Big'), node('/a/x', 'Tagged'),
    node('/a/l', 'Link', {pointers: {to: '/a/b'}}), node('/a/g', 'Group', {sets: {members: ['/a/p', '/a/b']}})]);

// Three Parts, a Link to the Tagged, an empty Group, a Group with two Bigs, and a Box inside the Box.
var BAD = box([node('/a/p', 'Part'), node('/a/b', 'Big'), node('/a/q', 'Big'), node('/a/x', 'Tagged'),
    node('/a/l', 'Link', {pointers: {to: '/a/x'}}), node('/a/g', 'Group'),
    node('/a/h', 'Group', {sets: {members: ['/a/b', '/a/q']}}), node('/a/in', 'Box')]);

function build(nodes) {
    var dsl = leanFix.generateDomainDSL({name: 'Boxes', rootType: 'Box', nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Box',
        text: 'constraintset Boxes for Box\n', types: types, nodes: nodes, rootId: '/a', theories: {}});
}

function lean(dir, name, source) {
    var file = path.join(dir, name);
    var run;
    fs.writeFileSync(file, source);
    run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    return {code: run.status, log: run.stdout + run.stderr};
}

// The model checked by Lean, then the check of what its META verdicts mean; `change` may alter that module.
function check(nodes, change) {
    var program = build(nodes);
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'meta-meaning-'));
    var run;
    var results;
    var module;
    try {
        assert.strictEqual(program.ok, true, program.error);
        run = lean(dir, 'model.lean', program.source);
        results = leanCheck.theoremResults({source: program.source, log: run.log, nodes: nodes, rootId: '/a', finished: true,
            exitCode: run.code, text: 'constraintset Boxes for Box\n'});
        module = leanCheck.metaMeaningModule(program, results);
        assert.ok(module, 'no META verdicts');
        run = lean(dir, 'meta.lean', change ? change(module.source) : module.source);
        return {results: results, meaning: leanCheck.metaMeaningResults(program, module, run.log, run.code === 0 || run.code === 1),
            log: run.log};
    } finally {
        fs.rmSync(dir, {recursive: true});
    }
}

function failedAt(results) {
    var at = {};
    results.theorems.filter(function (item) { return item.kind === 'meta' && item.status === 'failed'; }).forEach(function (item) {
        at[item.node] = true;
    });
    return Object.keys(at).sort();
}

describe('What the META rules mean', function () {
    this.timeout(300000);

    it('derives every META verdict of a model that meets the META', function () {
        var out = check(GOOD);
        assert.deepStrictEqual(failedAt(out.results), []);
        assert.strictEqual(out.meaning.status, 'proved', out.meaning.reason + '\n' + out.log);
        assert.strictEqual(out.meaning.nodes, GOOD.length);
        assert.strictEqual(out.meaning.broken, 0);
        assert.strictEqual(out.meaning.theorems.length, GOOD.length);
    });

    it('derives the verdicts where the META is broken: counts, targets, sets, children', function () {
        var out = check(BAD);
        // The Box (three Parts, a Box inside), the inner Box (no Part), the Link (to the Tagged), both Groups (empty; two Bigs).
        assert.deepStrictEqual(failedAt(out.results), ['/a', '/a/g', '/a/h', '/a/in', '/a/l']);
        assert.strictEqual(out.meaning.status, 'proved', out.meaning.reason + '\n' + out.log);
        assert.strictEqual(out.meaning.broken, 5);
    });

    it('refuses a META table that says something else than the language', function () {
        // The Link may point to anything tagged too: the generated rule refuses the Link of BAD, the table would not.
        var out = check(BAD, function (source) {
            var changed = source.replace(/(⟨"Link", [^\n]*?\[\("to", \[)(\d+)\]/, '$1$2, ' + '__TAG__]');
            var tag = /\.node (\d+) ⟨"Tag", /.exec(source)[1];
            assert.notStrictEqual(changed, source);
            return changed.replace('__TAG__', tag);
        });
        assert.strictEqual(out.meaning.status, 'disagrees');
        assert.deepStrictEqual(out.meaning.disagree.map(function (item) { return item.id; }), ['/a/l']);
    });
});
