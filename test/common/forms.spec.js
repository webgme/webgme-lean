/*eslint-env node, mocha*/
/**
 * The forms of the rule language beyond forall and exists, end to end through Lean: define, all, any, pointingTo, .siblings,
 * connectedStd, reachableStd, reachableBy, and functions that a theory gives to rules (docs/constraint-tutorial.md).
 * For each: a model where the rule holds, one where it is broken, the elements named, and Lean's proof that it is broken.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    constraintCheck = require('../../src/common/constraintCheck'),
    theories = require('../../src/common/theories'),
    metaLanguage = require('../../src/common/metaLanguage');

var LEAN_DIR = path.join(__dirname, '../../lean');
var THEORIES = path.join(__dirname, 'theories');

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

// A net of states. A Flow connects two states; a state may name the next one; a Group holds states in a set.
var language = metaLanguage.withKeys({
    root: {path: '', name: 'ROOT'},
    concepts: {
        '/1': concept('/1', 'FCO'),
        '/s': concept('/s', 'State', {pointers: {next: to(['/s'])}}),
        '/f': concept('/f', 'Flow', {pointers: {src: to(['/s']), dst: to(['/s'])}}),
        '/g': concept('/g', 'Group', {sets: {members: {own: true, min: null, max: null, targets: [
            {path: '/s', name: null, guid: null, min: null, max: null}]}}}),
        '/n': concept('/n', 'Net', {children: {min: null, max: null,
            targets: ['/s', '/f', '/g', '/n'].map(function (target) {
                return {path: target, name: null, guid: null, min: 0, max: null};
            })}})
    }
});

/**
 * A net /a with states, flows as 'a>b', `next` pointers as 'a>b', and a group holding `members`. States a and b are made unless
 * named otherwise. The inner net /a/in holds state z.
 */
function net(options) {
    function node(id, metaType, extra) {
        return Object.assign({id: id, name: id.split('/').pop(), metaType: metaType, attributes: {}, sets: {},
            pointers: {}, children: []}, extra);
    }
    var states = (options.states || ['a', 'b']).map(function (name) {
        var next = (options.next || []).filter(function (pair) { return pair.split('>')[0] === name; })[0];
        return node('/a/' + name, 'State', {pointers: next ? {next: '/a/' + next.split('>')[1]} : {}});
    });
    var flows = (options.flows || []).map(function (pair, i) {
        var ends = pair.split('>');
        return node('/a/f' + i, 'Flow', {pointers: {src: '/a/' + ends[0], dst: '/a/' + ends[1]}});
    });
    var group = node('/a/g', 'Group', {sets: {members: (options.members || []).map(function (name) { return '/a/' + name; })}});
    var inner = [node('/a/in/z', 'State')];
    var outer = states.concat(flows, [group]);
    return [node('/a', 'Net', {children: outer.map(function (item) { return item.id; }).concat('/a/in')})]
        .concat(outer, [node('/a/in', 'Net', {children: ['/a/in/z']})], inner);
}

function build(nodes, text, given) {
    var dsl = leanFix.generateDomainDSL({name: 'Forms', rootType: 'Net', nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Net', text: 'constraintset Forms for Net\n' + text,
        types: types, nodes: nodes, rootId: '/a', theories: given || {}
    });
}

function lean(file) {
    var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    return {status: run.status, log: run.stdout + run.stderr};
}

/**
 * Checks the rule R of `text` on the nodes: 'proved', the ids of the elements that break it, or {unknown: message}. A broken rule's
 * proofs must be accepted too.
 */
function check(nodes, text, given) {
    var full = 'constraintset Forms for Net\n' + text;
    var program = build(nodes, text, given);
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'forms-'));
    var file = path.join(dir, 'model.lean');
    var run;
    var results;
    var verdict;
    var rule;
    assert.strictEqual(program.ok, true, program.error);
    fs.writeFileSync(file, program.source);
    run = lean(file);
    results = leanCheck.theoremResults({source: program.source, log: run.log, nodes: nodes, rootId: '/a', finished: true,
        exitCode: run.status, text: full});
    rule = results.theorems.filter(function (item) { return item.name === 'R_holds'; })[0];
    if (rule.status === 'unknown') {
        fs.rmSync(dir, {recursive: true});
        return {unknown: rule.message};
    }
    assert.strictEqual(results.error, '', run.log);
    if (results.status === 'failed') {
        verdict = leanCheck.verdictModule(program, results, run.log, program.source);
        fs.writeFileSync(file, verdict);
        run = lean(file);
        assert.strictEqual(run.status, 0, run.log);
        assert.strictEqual(leanCheck.noteProofs({results: results, source: verdict, log: run.log, finished: true}), '');
        assert.strictEqual(rule.refutedBy, 'R_broken');
    }
    fs.rmSync(dir, {recursive: true});
    return rule.status === 'proved' ? 'proved' : rule.brokenBy.map(function (item) { return item.id; }).sort();
}

function rule(body) {
    return 'constraint R [error]\n' + body;
}

describe('forms beyond forall and exists (docs/constraint-tutorial.md)', function () {
    this.timeout(180000);

    var folder = process.env.WEBGME_LEAN_THEORIES;

    before(function () {
        var built = spawnSync('lake', ['build', 'WebGMELean'], {cwd: LEAN_DIR, encoding: 'utf8'});
        process.env.WEBGME_LEAN_THEORIES = THEORIES;
        if (built.error) {
            this.skip();
        }
        assert.strictEqual(built.status, 0, built.stdout + built.stderr);
    });

    after(function () {
        if (folder === undefined) {
            delete process.env.WEBGME_LEAN_THEORIES;
        } else {
            process.env.WEBGME_LEAN_THEORIES = folder;
        }
    });

    describe('define', function () {
        var text = 'define fed(s) = exists f in descendants(Flow): f->dst == s\n' +
            'define start(s) = s.name == "a"\n' + rule('forall s in State: start(s) or fed(s)');

        it('holds when every state but the start is fed, and names the one that is not', function () {
            assert.strictEqual(check(net({states: ['a', 'b'], flows: ['a>b']}), text), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b']}), text), ['/a/c']);
        });

        it('keeps an argument apart from a variable of the body that has the same name', function () {
            // f is the argument here, and the body ranges over its own f.
            var same = 'define fedFrom(s, f) = exists f in descendants(Flow): f->dst == s and f->src != s\n' +
                rule('forall f in State: f.name == "a" or fedFrom(f, f)');
            assert.strictEqual(check(net({states: ['a', 'b'], flows: ['a>b']}), same), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b'], flows: ['b>b']}), same), ['/a/b']);
        });

        it('says what is wrong with a definition', function () {
            [['define f(x) = f(x)\n' + rule('forall s in State: f(s)'), /uses itself/],
                ['define f(x) = g(x)\ndefine g(x) = f(x)\n' + rule('forall s in State: f(s)'), /uses itself, by way of g/],
                ['define f(x) = true\n' + rule('forall s in State: f(s, s)'), /f takes 1 argument \(x\), not 2/],
                ['define count(x) = 1\n' + rule('true'), /cannot give a new meaning to count/],
                ['define f(x) = true\ndefine f(y) = false\n' + rule('true'), /defined twice/]].forEach(function (pair) {
                var program = build(net({}), pair[0]);
                assert.strictEqual(program.ok, false);
                assert.match(program.error, pair[1]);
            });
        });
    });

    describe('all and any', function () {
        it('range over a set, and name the member that breaks the rule', function () {
            var text = rule('forall g in Group: all(s in g[members], s.name != "c")');
            assert.strictEqual(check(net({states: ['a', 'b', 'c'], members: ['a', 'b']}), text), 'proved');
            // As with forall inside forall, the inner element is named: what fails.
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], members: ['a', 'c']}), text), ['/a/c']);
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], members: ['a', 'c']}),
                rule('forall g in Group: any(s in g[members], s.name == "b")')), ['/a/g']);
        });

        it('range over the children of an element, which are of any concept', function () {
            var text = rule('any(x in n.children, x.name == "z")');
            // descendants(Net) is the nets below /a: only /a/in, which holds z.
            assert.strictEqual(check(net({}), rule('forall n in descendants(Net): any(x in n.children, x.name == "z")')), 'proved');
            assert.deepStrictEqual(check(net({}), rule('forall n in descendants(Net): any(x in n.children, x.name == "a")')),
                ['/a/in']);
            assert.match(build(net({}), text).error, /Unknown name "n"/);
        });

        it('range over pointingTo(...)', function () {
            var text = rule('forall s in State: s.name == "a" or any(f in pointingTo(s, Flow, "dst"), f->src != s)');
            assert.strictEqual(check(net({states: ['a', 'b'], flows: ['a>b']}), text), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b'], flows: ['b>b']}), text), ['/a/b']);
        });

        it('say what they need', function () {
            assert.match(build(net({}), rule('forall s in State: all(s, true)')).error, /takes an element of a collection/);
            assert.match(build(net({}), rule('forall s in State: all(x in s.name, true)')).error, /range over a concept/);
        });
    });

    describe('pointingTo', function () {
        it('counts the flows into a state', function () {
            var text = rule('forall s in State: count(pointingTo(s, Flow, "dst")) <= 1');
            assert.strictEqual(check(net({states: ['a', 'b'], flows: ['a>b']}), text), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b'], flows: ['a>b', 'b>b']}), text), ['/a/b']);
        });

        it('says what is wrong with a call', function () {
            assert.match(build(net({}), rule('forall s in State: isEmpty(pointingTo(s, Flow, "to"))')).error,
                /Flow has no pointer "to"/);
            assert.match(build(net({}), rule('forall s in State: isEmpty(pointingTo(s, Flow))')).error, /pointingTo takes/);
        });
    });

    describe('.siblings', function () {
        it('are the other nodes in the same parent', function () {
            var text = rule('forall s in State: all(o in s.siblings, o.name != s.name)');
            assert.strictEqual(check(net({states: ['a', 'b']}), text), 'proved');
            assert.strictEqual(check(net({states: ['a', 'b']}), rule('forall s in State: count(s.siblings) == 3')), 'proved');
            assert.strictEqual(check(net({states: ['a', 'b']}),
                rule('forall s in State: forall t in State: t == s or t in s.siblings')), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c']}), rule('forall s in State: count(s.siblings) == 3')),
                ['/a/a', '/a/b', '/a/c']);
        });

        it('need the whole model', function () {
            var dsl = leanFix.generateDomainDSL({name: 'Forms', rootType: 'Net', nodes: leanCheck.metamodelNodes(language)});
            var types = {};
            dsl.typeDefinitions.forEach(function (type) {
                types[type.name] = type;
            });
            var program = leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Net', types: types,
                nodes: net({}), rootId: '/a', constraintsOnly: true,
                text: 'constraintset Forms for Net\n' + rule('forall s in State: count(s.siblings) > 0')});
            assert.match(program.error, /needs the whole model/);
        });
    });

    describe('connectedStd', function () {
        it('reads a flow in one direction, or in both', function () {
            var directed = rule('forall s in State: forall t in State: s.name != "a" or t.name != "b" or ' +
                'connectedStd(s, t, Flow, directed)');
            var undirected = directed.replace('directed)', 'undirected)');
            assert.strictEqual(check(net({flows: ['a>b']}), directed), 'proved');
            // The inner element is named: b, which a does not lead to.
            assert.deepStrictEqual(check(net({flows: ['b>a']}), directed), ['/a/b']);
            assert.strictEqual(check(net({flows: ['b>a']}), undirected), 'proved');
        });

        it('wants the direction said, and names the form that replaced connected', function () {
            assert.match(build(net({}), rule('forall s in State: connectedStd(s, s, Flow)')).error, /directed or undirected/);
            assert.match(build(net({}), rule('forall s in State: connected(s, s, "next")')).error, /connected is now connectedStd/);
        });
    });

    describe('reachableStd', function () {
        var directed = rule('forall s in State: s.name == "a" or (exists t in State: t.name == "a" and ' +
            'reachableStd(t, s, Flow, directed))');

        it('follows flows from src to dst, over several steps', function () {
            assert.strictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b', 'b>c']}), directed), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b', 'c>b']}), directed), ['/a/c']);
        });

        it('follows flows either way when undirected', function () {
            var undirected = directed.replace(/directed\)/g, 'undirected)');
            assert.strictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b', 'c>b']}), undirected), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b']}), undirected), ['/a/c']);
        });

        it('needs one step at least: a state reaches itself only by way of a circle', function () {
            var self = rule('forall s in State: not reachableStd(s, s, Flow, directed)');
            assert.strictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b', 'b>c']}), self), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], flows: ['a>b', 'b>c', 'c>a']}), self),
                ['/a/a', '/a/b', '/a/c']);
        });

        it('wants the direction said, and names the form that replaced reachableVia', function () {
            assert.match(build(net({}), rule('forall s in State: reachableStd(s, s, Flow, both)')).error, /directed or undirected/);
            assert.match(build(net({}), rule('forall s in State: reachableStd(s, s, State, directed)')).error,
                /State has no pointer "src"/);
            assert.match(build(net({}), rule('forall s in State: reachableVia(s, s, Flow, "src", "dst")')).error,
                /reachableVia is now reachableStd/);
        });
    });

    describe('reachableBy', function () {
        var text = rule('forall s in State: s.name == "a" or (exists t in State: t.name == "a" and reachableBy(t, s, "next"))');

        it('follows a pointer from node to node', function () {
            assert.strictEqual(check(net({states: ['a', 'b', 'c'], next: ['a>b', 'b>c']}), text), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b', 'c'], next: ['a>b', 'c>b']}), text), ['/a/c']);
        });

        it('says when no concept has the pointer', function () {
            assert.match(build(net({}), rule('forall s in State: reachableBy(s, s, "after")')).error, /No concept has a pointer "after"/);
        });
    });

    describe('functions of a theory', function () {
        it('are called by name, with the elements and values of the rule', function () {
            var text = 'uses NetHelpers\n' + rule('forall s in State: named(s) and fedAtMost(s, 1)');
            var given = theories.forText(text);
            assert.ok(given.NetHelpers, 'test/common/theories/NetHelpers');
            assert.strictEqual(check(net({states: ['a', 'b'], flows: ['a>b']}), text, given), 'proved');
            assert.deepStrictEqual(check(net({states: ['a', 'b'], flows: ['a>b', 'a>b']}), text, given), ['/a/b']);
        });

        it('say what they take', function () {
            var text = 'uses NetHelpers\n' + rule('forall g in Group: named(g)');
            assert.match(build(net({}), text, theories.forText(text)).error, /named takes a State, and g is a Group/);
            text = 'uses NetHelpers\n' + rule('forall s in State: named(s, s)');
            assert.match(build(net({}), text, theories.forText(text)).error, /named takes 1 argument/);
        });

        it('give no verdict when a proof rests on an axiom that Lean takes on trust', function () {
            var text = 'uses Trusting\n' + rule('forall s in State: fine(s)');
            var result = check(net({}), text, theories.forText(text));
            assert.ok(result.unknown, JSON.stringify(result));
            assert.match(result.unknown, /sorry/);
        });

        it('are looked up first in the folder of the project kind', function () {
            assert.strictEqual(theories.forText('uses Kinds\n', 'NetKind').Kinds.about, 'For nets.');
            assert.strictEqual(theories.forText('uses Kinds\n', 'Other').Kinds.about, 'For any language.');
            assert.strictEqual(theories.forText('uses Kinds\n').Kinds.about, 'For any language.');
            assert.strictEqual(theories.forText('uses Kinds\n', '../NetKind').Kinds.about, 'For any language.');
        });
    });

    describe('the editor', function () {
        it('accepts every form, and names the two that were replaced', function () {
            assert.strictEqual(constraintCheck.checkText('define f(s) = true\nconstraint R [error]\nforall s in State: f(s) and ' +
                'all(x in s.siblings, true) and any(x in pointingTo(s, Flow, "dst"), true) and ' +
                'reachableStd(s, s, Flow, directed) and connectedStd(s, s, Flow, undirected) and reachableBy(s, s, "next")').ok, true);
            assert.deepStrictEqual(constraintCheck.checkText('constraint R [error]\nforall s in State: reachableVia(s, s, Flow, "a", "b") ' +
                'or connected(s, s, "next")').messages.map(function (item) { return item.message.split(' ').slice(0, 3).join(' '); }),
            ['reachableVia is now', 'connected is now']);
        });
    });
});
