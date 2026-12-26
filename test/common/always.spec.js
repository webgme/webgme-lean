/*eslint-env node, mocha*/
/** Rules about behavior, `always`, end to end (docs/always.md), with the theory in test/common/theories. */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    constraintCheck = require('../../src/common/constraintCheck'),
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    theories = require('../../src/common/theories'),
    verdicts = require('../../src/common/verdicts');

var LEAN_DIR = path.join(__dirname, '../../lean');
var HEADER = 'constraintset S for Plant\nuses Leaks\n';

function rule(name, body) {
    return '// A rule.\nconstraint ' + name + ' [error]\n' + body + '\n';
}

// `tanks` as {name: [level, leak]}.
function build(text, tanks) {
    function concept(name, more) {
        return Object.assign({name: name, isAbstract: false, baseType: name === 'FCO' ? null : 'FCO', mixins: [],
            attributes: [], pointers: [], sets: [], containments: []}, more);
    }
    var dsl = leanFix.generateDomainDSL({name: 'Plants', rootType: 'Plant', nodes: [
        concept('FCO', {attributes: [{name: 'name', type: 'string'}]}),
        concept('Plant', {containments: [{childType: 'Tank', min: 0, max: null}, {childType: 'Pump', min: 0, max: null}]}),
        concept('Tank', {attributes: ['level', 'leak', 'top'].map(function (name) { return {name: name, type: 'float'}; })}),
        concept('Pump')
    ]});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    var names = Object.keys(tanks || {});
    var options = {
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Plant', types: types, rootId: '/1', text: text, theories: theories.forText(text),
        nodes: [{id: '/1', name: 'p', metaType: 'Plant', attributes: {name: 'p'}, pointers: {}, sets: {},
            children: names.map(function (name) { return '/1/' + name; })}].concat(names.map(function (name) {
            return {id: '/1/' + name, name: name, metaType: 'Tank', pointers: {}, sets: {}, children: [],
                attributes: {name: name, level: tanks[name][0], leak: tanks[name][1], top: 2.5}};
        }))
    };
    return {options: options, program: leanCheck.buildProgram(options)};
}

function lean(source, dir, name) {
    fs.writeFileSync(path.join(dir, name), source);
    return spawnSync('lake', ['env', 'lean', path.join(dir, name)], {cwd: LEAN_DIR, encoding: 'utf8'});
}

function check(text, tanks) {
    var built = build(HEADER + text, tanks);
    assert.ok(built.program.ok, built.program.error);
    assert.strictEqual(spawnSync('lake', ['build', 'WebGMELean.Always', 'WebGMELean.Network'], {cwd: LEAN_DIR}).status, 0);
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'always-'));
    try {
        var run = lean(built.program.source, dir, 'model.lean');
        var options = {source: built.program.source, log: run.stdout + run.stderr, text: built.options.text, nodes: built.options.nodes,
            rootId: '/1', exitCode: run.status, finished: true, always: built.program.always};
        var results = leanCheck.theoremResults(options);
        return {
            results: results, log: options.log, diagnosis: leanCheck.diagnoseRun(Object.assign({ok: run.status === 0}, options)),
            items: verdicts.ofEvidence({theorems: results.theorems, general: []}),
            labels: verdicts.ofEvidence({theorems: results.theorems, general: []}).map(function (item) { return item.name + ': ' + item.label; })
        };
    } finally {
        fs.rmSync(dir, {recursive: true});
    }
}

describe('always(...) (docs/always.md)', function () {
    var folder = process.env.WEBGME_LEAN_THEORIES;
    this.timeout(60000);

    before(function () { process.env.WEBGME_LEAN_THEORIES = path.join(__dirname, 'theories'); });
    after(function () {
        delete process.env.WEBGME_LEAN_THEORIES;
        if (folder !== undefined) {
            process.env.WEBGME_LEAN_THEORIES = folder;
        }
    });

    it('is proved for every moment, or not shown with the place and the reason', function () {
        var found = check(rule('Dry', 'forall b in Tank: always abs(b.h) <= 2') + rule('Low', 'forall t in Tank: always abs(t.h) <= 1.5') +
            rule('BelowTop', 'forall x in Tank: always abs(x.h) <= x.top') + rule('Some', 'forall x in Tank where x.name == "a": always abs(x.h) <= 0.1') +
            rule('Named', 'forall x in Tank: x.name != ""'), {a: [0.1, 0.5], b: [2, 0]});
        assert.deepStrictEqual(found.labels, ['Dry: Always holds', 'Low: Not shown', 'BelowTop: Always holds', 'Some: Always holds', 'Named: Holds'], found.log);
        assert.deepStrictEqual(found.items[1].brokenBy.map(function (node) { return [node.id, node.name, node.place, node.parent]; }),
            [['/1/b', 'b', 'b', '/1']]);
        assert.ok(/not say that the rule is broken.*fuller than that/.test(found.items[1].detail), found.items[1].detail);
        assert.strictEqual(found.results.status, 'failed');
        assert.ok(found.diagnosis.failures.some(function (failure) { return /^Not shown: Low\./.test(failure.detail); }), JSON.stringify(found.diagnosis));
    });

    it('is not shown when the model is none the theory is about, although Lean takes the theorem itself', function () {
        var found = check(rule('Dry', 'forall x in Tank: always abs(x.h) <= 2'), {a: [1, -0.5]});
        assert.deepStrictEqual(found.labels, ['Dry: Not shown'], found.log);
        assert.ok(/no tank has a leak below zero/.test(found.items[0].detail));
        assert.deepStrictEqual(found.items[0].brokenBy, []);
    });

    it('says what is wrong with a rule it cannot read', function () {
        function error(text) { return build(text, {}).program.error; }
        assert.ok(/never abs\(x.quantity\) > limit/.test(error(HEADER + rule('A', 'forall x in Tank: never abs(x.h) <= 2'))));
        assert.ok(/no theory "Pumps"/.test(error('constraintset S for Plant\nuses Pumps\n' + rule('A', 'forall x in Tank: x.name != ""'))));
        assert.ok(/has the form/.test(error(HEADER + rule('A', 'forall x in Tank: always x.h <= 2'))));
        assert.ok(/has the form/.test(error(HEADER + rule('A', 'exists x in Tank: always abs(x.h) <= 2'))));
        assert.ok(/has the form/.test(error(HEADER + rule('A', 'forall x in Tank: x.level > 0 implies (always abs(x.h) <= 2)'))));
        assert.ok(/Known: h of Tank/.test(error(HEADER + rule('A', 'forall x in Tank: always abs(x.speed) <= 2'))));
        assert.ok(/must be a number/.test(error(HEADER + rule('A', 'forall x in Tank: always abs(x.h) <= x.name'))));
    });

    it('reads never as always with the limit the other way', function () {
        var found = check(rule('Dry', 'forall b in Tank: never abs(b.h) > 2') + rule('Low', 'forall t in Tank: never abs(t.h) > 1.5'),
            {a: [0.1, 0.5], b: [2, 0]});
        assert.deepStrictEqual(found.labels, ['Dry: Always holds', 'Low: Not shown'], found.log);
    });

    it('does not show eventually, for which the theory has no law', function () {
        var found = check(rule('Empties', 'forall b in Tank: eventually abs(b.h) <= 0.1'), {a: [1, 0.5]});
        assert.deepStrictEqual(found.labels, ['Empties: Not shown'], found.log);
        assert.ok(/a law for eventually/.test(found.items[0].detail), found.items[0].detail);
    });

    it('does not show a rule of a language that has no runs', function () {
        var built = build('constraintset S for Plant\n' + rule('A', 'forall x in Tank: always abs(x.h) <= 2'), {a: [1, 1]});
        assert.ok(built.program.ok, built.program.error);
        assert.ok(/defines no runs/.test(built.program.always[0].needs[0].text));
    });

    it('names only the rule that is wrong', function () {
        var built = build(HEADER + rule('Good', 'forall x in Tank: always abs(x.h) <= 2') + rule('Bad', 'forall x in Tank: always x.h <= 2'), {a: [1, 1]});
        assert.deepStrictEqual(Object.keys(leanCheck.invalidRules(built.options, built.program)), ['Bad']);
    });

    it('does not take a theory from outside its folder', function () {
        assert.deepStrictEqual(theories.forText('constraintset S for Plant\nuses NotThere\n'), {});
        assert.throws(function () { constraintCheck.parseText('constraintset S for Plant\nuses ../secret\n'); });
    });

    it('checks that what the theory reads is what WebGME holds, and refuses a raw model that differs', function () {
        process.env.WEBGME_LEAN_THEORIES = path.join(__dirname, 'theories');
        var built = build(HEADER + rule('Dry', 'forall x in Tank: always abs(x.h) <= 2'), {a: [1, 0.5], b: [0.5, 1]});
        assert.ok(built.program.ok, built.program.error);
        assert.strictEqual(spawnSync('lake', ['build', 'WebGMELean.RulesFacts', 'WebGMELean.Always', 'WebGMELean.Network'],
            {cwd: LEAN_DIR}).status, 0);
        function inputs(change) {
            var program = built.program;
            var ns = program.namespace;
            var module = leanCheck.meaningModule(program, {Dry: 'holds'}, 'Generated.Check');
            var head = module.source.split('namespace ' + ns + '\n\n')[0] + 'namespace ' + ns + '\n\n';
            var body = module.source.slice(head.length).replace(new RegExp('\nend ' + ns + '\n$'), '');
            var before = 'import WebGMELean.RulesFacts\n' + program.source.replace(new RegExp('end ' + ns + '\n$'), '') + '\n';
            var shift = before.split('\n').length - head.split('\n').length;
            var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'always-'));
            try {
                var run = lean(before + (change ? change(body) : body) + '\nend ' + ns + '\n', dir, 'meaning.lean');
                return leanCheck.meaningResults(program, {Dry: 'holds'}, {facts: module.facts.map(function (fact) {
                    return Object.assign({}, fact, {line: fact.line + shift});
                })}, run.stdout)[0];
            } finally {
                fs.rmSync(dir, {recursive: true});
            }
        }
        var found = inputs();
        assert.strictEqual(found.status, 'inputs proved', JSON.stringify(found));
        assert.ok(/the theory Leaks is trusted; what it reads is checked/.test(found.reason), found.reason);
        var changed = inputs(function (body) {
            // In the raw model, tank a starts higher than the generated one says.
            return body.replace('("level", (.num (1)))', '("level", (.num (1.5)))');
        });
        assert.strictEqual(changed.status, 'inputs failed', JSON.stringify(changed));
        process.env.WEBGME_LEAN_THEORIES = folder;
        if (folder === undefined) {
            delete process.env.WEBGME_LEAN_THEORIES;
        }
    });

    it('leaves "always" and "uses" free as names', function () {
        var built = build('constraintset S for Plant\n' + rule('A', 'forall always in Tank: forall uses in Tank: always.name == uses.name'), {});
        assert.ok(built.program.ok, built.program.error);
    });
});
