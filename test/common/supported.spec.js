/*eslint-env node, mocha*/
/**
 * supported(...) end to end (docs/lean-encoding.md#support): a claim is supported when something is
 * given in its support and all of that is supported too, down to evidence. What that amounts to is
 * proved in lean/WebGMELean/Argument.lean; these tests check that the model reaches it correctly.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    guids = require('./guids'),
    leanCheck = guids(require('../../src/common/leanCheck')),
    metaLanguage = require('../../src/common/metaLanguage');

var LEAN_DIR = path.join(__dirname, '../../lean');
var RULE = 'forall c in descendants(Claim): supported(c, Link, Evidence, Away->to)';

function concept(pathOf, name, extra) {
    return Object.assign({
        path: pathOf, guid: name.toLowerCase() + '-guid', name: name, fullyQualifiedName: name,
        isAbstract: false, base: pathOf === '/1' ? null : '/1', mixins: [],
        attributes: {name: {type: 'string', own: pathOf === '/1'}}, pointers: {}, sets: {}, children: null
    }, extra);
}

function to(paths) {
    return {own: true, min: 0, max: 1, targets: paths.map(function (target) {
        return {path: target, name: null, guid: null, min: 0, max: 1};
    })};
}

var language = metaLanguage.withKeys({
    root: {path: '', name: 'ROOT'},
    concepts: {
        '/1': concept('/1', 'FCO'),
        '/c': concept('/c', 'Claim'),
        '/e': concept('/e', 'Evidence'),
        '/w': concept('/w', 'Away', {pointers: {to: to(['/c'])}}),
        '/l': concept('/l', 'Link', {pointers: {src: to(['/c']), dst: to(['/c', '/e', '/w'])}}),
        '/m': concept('/m', 'Case', {children: {min: null, max: null,
            targets: ['/c', '/e', '/w', '/l', '/m'].map(function (target) {
                return {path: target, name: null, guid: null, min: 0, max: null};
            })}})
    }
});

// `links` as 'c1>e1'. The second case, /a/b, holds claim d, its evidence f, and the link between them.
function nodesOf(links, awayTo) {
    function node(id, metaType, pointers, children) {
        return {id: id, name: id.split('/').pop(), metaType: metaType, attributes: {}, sets: {},
            pointers: pointers || {}, children: children || []};
    }
    function at(name) {
        return name === 'd' || name === 'f' ? '/a/b/' + name : name ? '/a/' + name : null;
    }
    var inner = [node('/a/b/d', 'Claim'), node('/a/b/f', 'Evidence')];
    var outer = [node('/a/c1', 'Claim'), node('/a/c2', 'Claim'), node('/a/e1', 'Evidence'),
        node('/a/w', 'Away', {to: awayTo === undefined ? '/a/b/d' : awayTo})];
    links.forEach(function (link, i) {
        var ends = link.split('>');
        outer.push(node('/a/l' + i, 'Link', {src: at(ends[0]), dst: at(ends[1])}));
    });
    return [node('/a', 'Case', {}, outer.map(function (item) { return item.id; }).concat('/a/b'))]
        .concat(outer, [node('/a/b', 'Case', {}, inner.map(function (item) { return item.id; }))], inner);
}

function build(nodes, rule) {
    var dsl = leanFix.generateDomainDSL({name: 'Support', rootType: 'Case',
        nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Case',
        text: 'constraintset Support for Case\nconstraint Backed [error]\n' + (rule || RULE),
        types: types, nodes: nodes, rootId: '/a'
    });
}

// Every broken rule has a proof that it is broken, and Lean accepts the whole file.
function prove(program, results, log, file) {
    var source = leanCheck.verdictModule(program, results, log, program.source);
    var run;
    fs.writeFileSync(file, source);
    run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    assert.strictEqual(run.status, 0, run.stdout + run.stderr);
    assert.strictEqual(leanCheck.noteProofs({results: results, source: source, log: run.stdout + run.stderr, finished: true}), '');
    results.theorems.filter(function (item) { return item.name === 'Backed_holds'; }).forEach(function (item) {
        assert.strictEqual(item.refutedBy, 'Backed_broken');
        assert.deepStrictEqual(item.locatedBy, ['Backed_broken_at']);
    });
}

function check(nodes, rule) {
    var program = build(nodes, rule);
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'supported-'));
    var file = path.join(dir, 'model.lean');
    var run;
    var results;
    assert.strictEqual(program.ok, true, program.error);
    fs.writeFileSync(file, program.source);
    run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    results = leanCheck.theoremResults({
        source: program.source, log: run.stdout + run.stderr, nodes: nodes, rootId: '/a', finished: true,
        exitCode: run.status, text: 'constraintset Support for Case\nconstraint Backed [error]\n' + (rule || RULE)
    });
    assert.strictEqual(results.error, '');
    if (results.status === 'failed') {
        prove(program, results, run.stdout, file);
    }
    fs.rmSync(dir, {recursive: true});
    results.theorems.filter(function (item) { return item.kind === 'generator'; }).forEach(function (item) {
        assert.strictEqual(item.status, 'proved', item.name);
    });
    run = results.theorems.filter(function (item) { return item.name === 'Backed_holds'; })[0];
    return run.status === 'proved' ? 'proved' : run.brokenBy.map(function (item) { return item.id; }).sort();
}

describe('supported(...) (docs/lean-encoding.md#support)', function () {
    this.timeout(180000);

    before(function () {
        var built = spawnSync('lake', ['build', 'WebGMELean.Argument'], {cwd: LEAN_DIR, encoding: 'utf8'});
        if (built.error) {
            this.skip();
        }
        assert.strictEqual(built.status, 0, built.stdout + built.stderr);
    });

    it('holds when every claim ends in evidence, also by way of another model', function () {
        assert.strictEqual(check(nodesOf(['c1>c2', 'c1>w', 'c2>e1', 'd>f'])), 'proved');
    });

    it('names the undeveloped claim, not the claims above it', function () {
        assert.deepStrictEqual(check(nodesOf(['c1>c2', 'c1>e1', 'd>f'])), ['/a/c2']);
        assert.deepStrictEqual(check(nodesOf(['c1>c2', 'c1>w', 'c2>e1'])), ['/a/b/d']);
    });

    // Groups of claims in a row, each row ending in the evidence; the `broken` ones end in nothing.
    function rows(count, length, broken) {
        var nodes = nodesOf(['c1>e1', 'c2>e1', 'd>f']);
        function add(id, metaType, pointers) {
            nodes.push({id: '/a/' + id, name: id, metaType: metaType, attributes: {}, sets: {}, pointers: pointers || {}, children: []});
            nodes[0].children.push('/a/' + id);
        }
        Array.from({length: count * length}, function (_, i) {
            var last = i % length === length - 1;
            add('r' + i, 'Claim');
            if (!last || broken.indexOf(Math.floor(i / length)) === -1) {
                add('k' + i, 'Link', {src: '/a/r' + i, dst: last ? '/a/e1' : '/a/r' + (i + 1)});
            }
        });
        return nodes;
    }

    it('gives every definition a name of its own, whatever the size of the model', function () {
        var count;
        var names;
        for (count = 1; count < 700; count += 1) {
            names = build(rows(count, 1, [])).source.match(/^def \S+/gm);
            assert.strictEqual(new Set(names).size, names.length, count + ' claims');
        }
    });

    it('answers for hundreds of claims, and for a long row of them', function () {
        assert.strictEqual(check(rows(60, 5, [])), 'proved');
        assert.deepStrictEqual(check(rows(60, 5, [7, 50])), ['/a/r254', '/a/r39']);
        assert.strictEqual(check(rows(1, 150, [])), 'proved');
        assert.deepStrictEqual(check(rows(1, 150, [0])), ['/a/r149']);
    });

    it('is broken by a circle, also one that closes through another model', function () {
        assert.deepStrictEqual(check(nodesOf(['c1>c2', 'c2>c1', 'c2>e1', 'd>f'])), ['/a/c1', '/a/c2']);
        assert.deepStrictEqual(check(nodesOf(['c1>w', 'c2>e1', 'd>c1', 'd>f'])), ['/a/b/d', '/a/c1', '/a/w']);
    });

    it('is broken by an arrow or a reference that leads nowhere', function () {
        assert.deepStrictEqual(check(nodesOf(['c1>e1', 'c1>', 'c2>e1', 'd>f'])), ['/a/c1']);
        assert.deepStrictEqual(check(nodesOf(['c1>w', 'c2>e1', 'd>f'], null)), ['/a/w']);
        assert.deepStrictEqual(check(nodesOf(['c1>w', 'c2>e1', 'd>f'], '/elsewhere')), ['/a/w']);
    });

    it('names the places below a nested forall, once each', function () {
        var nested = 'forall m in descendants(Case): forall c in descendants(Claim, m): supported(c, Link, Evidence, Away->to)';
        assert.deepStrictEqual(check(nodesOf(['c1>e1', 'c2>e1']), nested), ['/a/b/d']);
        assert.deepStrictEqual(check(nodesOf(['c2>e1', 'd>c1', 'd>f']), nested), ['/a/c1']);
    });

    it('has a proof only for the whole list: Lean refuses one with an element left out or added', function () {
        var nodes = nodesOf(['c1>e1']);
        var program = build(nodes);
        var results = {status: 'failed', theorems: [{name: 'Backed_holds', status: 'failed'}]};
        var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'supported-'));
        var file = path.join(dir, 'model.lean');
        // Lean prints the GUIDs of the places.
        function accepted(paths) {
            var ids = paths.split(' ').map(guids.guidOf).join(' ');
            var source = leanCheck.verdictModule(program, results, '_offending Backed ' + ids, program.source);
            var run;
            assert.match(source, /every element asked about is supported, is one of these, or rests on one/);
            fs.writeFileSync(file, source);
            run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
            return leanCheck.noteProofs({results: results, source: source, log: run.stdout + run.stderr, finished: true});
        }
        assert.strictEqual(accepted('/a/c2 /a/b/d'), '');
        assert.match(accepted('/a/c2'), /Backed_broken_at/);
        assert.match(accepted('/a/c2 /a/b/d /a/c1'), /Backed_broken_at/);
        fs.rmSync(dir, {recursive: true});
    });

    it('does not follow a reference it was not told about', function () {
        assert.deepStrictEqual(check(nodesOf(['c1>w', 'c2>e1', 'd>f']),
            'forall c in descendants(Claim): supported(c, Link, Evidence)'), ['/a/w']);
    });

    it('says what is wrong with a call it cannot read', function () {
        assert.match(build(nodesOf([]), 'forall c in descendants(Claim): supported(c, Link)').error, /supported takes/);
        assert.match(build(nodesOf([]), 'forall c in descendants(Claim): supported(c, Claim, Evidence)').error,
            /Claim has no pointer "src"/);
        assert.match(build(nodesOf([]), 'forall c in descendants(Claim): supported(c, Link, Nothing)').error,
            /Unknown concept "Nothing"/);
    });

    it('is accepted by the editor, which names an unknown concept', function () {
        var server = metaLanguage.createLanguageServer(language);
        var head = 'constraintset Support for Case\nconstraint Backed [error]\n';
        assert.deepStrictEqual(server.validate(head + RULE), []);
        assert.match(server.validate(head + RULE.replace('Evidence', 'Nothing'))[0].message, /Nothing/);
    });
});
