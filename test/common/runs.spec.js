/*eslint-env node, mocha*/
/**
 * always, never and eventually over the runs of a language (docs/always.md#runs), end to end through Lean. Statecharts declare
 * discrete runs (theories/StateChart/StatechartRuns.json): a run starts in an InitState and moves along transitions. A language
 * that declares no runs gets Not shown.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('../../src/common/leanCheck'),
    constraintCheck = require('../../src/common/constraintCheck'),
    theories = require('../../src/common/theories');

var LEAN_DIR = path.join(__dirname, '../../lean');
var THEORIES = path.join(__dirname, '../../theories');
var metamodel = JSON.parse(fs.readFileSync(path.join(__dirname, '../../examples/statechart/metamodel.json'), 'utf8'));
var HEADER = 'constraintset S for StateChart\nuses StatechartRuns\n';

/**
 * A chart /c: `init` is the InitState, `ends` are EndStates, every other name in `steps` ('a>b') is a State. `alone` adds states
 * that no transition touches.
 */
function chart(steps, ends, alone) {
    var names = ['init'];
    steps.concat(alone || []).forEach(function (step) {
        step.split('>').forEach(function (name) {
            if (names.indexOf(name) === -1) {
                names.push(name);
            }
        });
    });
    function node(id, metaType, extra) {
        return Object.assign({id: id, name: id.split('/').pop(), metaType: metaType, attributes: {name: id.split('/').pop()}, sets: {},
            pointers: {}, children: []}, extra);
    }
    var states = names.map(function (name) {
        return node('/c/' + name, name === 'init' ? 'InitState' : (ends || []).indexOf(name) !== -1 ? 'EndState' : 'State');
    });
    var transitions = steps.map(function (step, i) {
        var ends2 = step.split('>');
        return node('/c/t' + i, 'Transition', {attributes: {event: 'e', guard: ''}, pointers: {src: '/c/' + ends2[0], dst: '/c/' + ends2[1]}});
    });
    var children = states.concat(transitions);
    return [node('/c', 'StateChart', {children: children.map(function (item) { return item.id; })})].concat(children);
}

function build(nodes, text) {
    var dsl = leanFix.generateDomainDSL(metamodel);
    var types = {};
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    return leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'StateChart', rootId: '/c', nodes: nodes,
        text: text, types: types, theories: theories.forText(text, 'StateChart')});
}

function lean(file) {
    var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    return {status: run.status, log: run.stdout + run.stderr};
}

/** The verdict on rule R: 'proved', the ids named when it is broken (with the proofs accepted), or {notShown: message}. */
function check(nodes, body, header) {
    var text = (header === undefined ? HEADER : header) + 'constraint R [error]\n' + body + '\n';
    var program = build(nodes, text);
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'runs-'));
    var file = path.join(dir, 'model.lean');
    var run;
    var results;
    var rule;
    assert.strictEqual(program.ok, true, program.error);
    fs.writeFileSync(file, program.source);
    run = lean(file);
    results = leanCheck.theoremResults({source: program.source, log: run.log, nodes: nodes, rootId: '/c', finished: true,
        exitCode: run.status, text: text, always: program.always});
    rule = results.theorems.filter(function (item) { return item.name === 'R_holds'; })[0];
    try {
        if (rule.status === 'not-shown') {
            return {notShown: rule.message};
        }
        assert.strictEqual(results.error, '', run.log);
        if (rule.status === 'failed') {
            var verdict = leanCheck.verdictModule(program, results, run.log, program.source);
            fs.writeFileSync(file, verdict);
            run = lean(file);
            assert.strictEqual(run.status, 0, run.log);
            assert.strictEqual(leanCheck.noteProofs({results: results, source: verdict, log: run.log, finished: true}), '');
            assert.strictEqual(rule.refutedBy, 'R_broken');
            return rule.brokenBy.map(function (item) { return item.id; }).sort();
        }
        assert.strictEqual(rule.status, 'proved', run.log);
        return 'proved';
    } finally {
        fs.rmSync(dir, {recursive: true});
    }
}

describe('runs: always, never, eventually (docs/always.md#runs)', function () {
    this.timeout(180000);

    var folder = process.env.WEBGME_LEAN_THEORIES;
    // init -> a -> b -> init, and init -> end: a light that can be switched off. off is never entered.
    var light = chart(['init>a', 'a>b', 'b>init', 'init>end'], ['end'], ['off']);

    before(function () {
        assert.strictEqual(spawnSync('lake', ['build', 'WebGMELean'], {cwd: LEAN_DIR}).status, 0);
        process.env.WEBGME_LEAN_THEORIES = THEORIES;
    });
    after(function () {
        delete process.env.WEBGME_LEAN_THEORIES;
        if (folder !== undefined) {
            process.env.WEBGME_LEAN_THEORIES = folder;
        }
    });

    describe('always', function () {
        it('holds when every state a run reaches meets the rule; a state no run reaches does not count', function () {
            assert.strictEqual(check(light, 'always active.name != "off"'), 'proved');
        });
        it('is broken at the states that runs reach and that break the rule', function () {
            assert.deepStrictEqual(check(light, 'always active.name != "a" and active.name != "b"'), ['/c/a', '/c/b']);
        });
        it('counts the start as reached', function () {
            assert.deepStrictEqual(check(light, 'always active.name != "init"'), ['/c/init']);
        });
        it('can ask about the rest of the model', function () {
            assert.strictEqual(check(light, 'always (exists t in Transition: t->src == active) or (exists e in EndState: e == active)'), 'proved');
        });
    });

    describe('never', function () {
        it('is always not', function () {
            assert.strictEqual(check(light, 'never active.name == "off"'), 'proved');
            assert.deepStrictEqual(check(light, 'never active.name == "end"'), ['/c/end']);
        });
    });

    describe('eventually', function () {
        it('holds when every run comes to such a state', function () {
            assert.strictEqual(check(chart(['init>a', 'a>b', 'init>b'], ['b']), 'eventually active.name == "b"'), 'proved');
        });
        it('does not care where a run goes after it', function () {
            assert.strictEqual(check(light, 'eventually active.name == "init"'), 'proved');
        });
        it('is broken by a run that goes round in a circle before it, and names the states of the circle', function () {
            assert.deepStrictEqual(check(light, 'eventually active.name == "end"'), ['/c/a', '/c/b', '/c/init']);
        });
        it('is broken by a run that stops before it, and names where', function () {
            assert.deepStrictEqual(check(chart(['init>a', 'init>b', 'b>end'], ['end']), 'eventually active.name == "end"'), ['/c/a']);
        });
        it('has a theorem that says what it means for every model', function () {
            var program = build(light, HEADER + 'constraint R [error]\neventually active.name == "end"\n');
            assert.deepStrictEqual(program.general.map(function (item) { return item.name; }), ['R_means']);
            assert.ok(/every run from it reaches a State that meets the condition/.test(program.general[0].meaning));
            var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'runs-'));
            var file = path.join(dir, 'General.lean');
            fs.writeFileSync(file, 'import WebGMELean.Argument\nimport WebGMELean.Reach\n' + [program.domainModule, program.constraintsModule,
                program.generalModule].join('\n').replace(/^import .*$/gm, ''));
            var run = lean(file);
            fs.rmSync(dir, {recursive: true});
            assert.strictEqual(run.status, 0, run.log);
            assert.ok(!/sorryAx|error/.test(run.log), run.log);
        });
    });

    describe('without runs', function () {
        it('is not shown, with the reason', function () {
            var found = check(light, 'always active.name != "off"', 'constraintset S for StateChart\n');
            assert.ok(/defines no runs/.test(found.notShown), found.notShown);
        });
    });

    describe('what it says about a rule it cannot read', function () {
        function error(body) {
            return build(light, HEADER + 'constraint R [error]\n' + body + '\n').error;
        }
        it('wants the word at the top, about the state a run is in', function () {
            assert.ok(/talks about active, the State a run is in/.test(error('forall s in State: always s.name != ""')));
        });
        it('says which concept of the runs is missing', function () {
            var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'runs-'));
            fs.mkdirSync(path.join(dir, 'StateChart'));
            fs.writeFileSync(path.join(dir, 'StateChart', 'StatechartRuns.json'),
                JSON.stringify({scope: 'StateChart', runs: {start: 'Start', step: 'Transition', state: {name: 'active', of: 'State'}}}));
            process.env.WEBGME_LEAN_THEORIES = dir;
            try {
                var said = error('always active.name != ""');
                assert.ok(/name the concept Start/.test(said), said);
            } finally {
                process.env.WEBGME_LEAN_THEORIES = THEORIES;
                fs.rmSync(dir, {recursive: true});
            }
        });
    });

    describe('theories with runs', function () {
        it('need no Lean file', function () {
            var found = theories.forText(HEADER, 'StateChart');
            assert.deepStrictEqual(Object.keys(found), ['StatechartRuns']);
            assert.strictEqual(found.StatechartRuns.source, '');
            assert.strictEqual(found.StatechartRuns.runs.start, 'InitState');
        });
        it('are found only in the folder of their kind here', function () {
            assert.deepStrictEqual(theories.forText(HEADER, 'Other'), {});
        });
    });

    describe('the words', function () {
        it('are read by the editor, and stay free as names', function () {
            assert.deepStrictEqual(constraintCheck.checkText(HEADER + 'constraint A [error]\nnever active.name == ""\n' +
                'constraint B [error]\neventually not (active.name == "")\n' +
                'constraint C [error]\nforall never in State: never.name != ""\n').messages, []);
        });
    });
});
