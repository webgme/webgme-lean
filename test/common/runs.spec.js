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
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    constraintCheck = require('../../src/common/constraintCheck'),
    theories = require('../../src/common/theories');

var LEAN_DIR = path.join(__dirname, '../../lean');
var THEORIES = path.join(__dirname, '../../theories');
var metamodel = JSON.parse(fs.readFileSync(path.join(__dirname, '../../examples/statechart/metamodel.json'), 'utf8'));
var HEADER = 'constraintset S for StateChart\nuses StatechartRuns\n';

/**
 * A chart /c: `init` is the InitState, `ends` are EndStates, every other name in `steps` ('a>b') is a State. A step 'a>b!' has no
 * event, so it is forced. `alone` adds states that no transition touches.
 */
function chart(steps, ends, alone) {
    var names = ['init'];
    steps.concat(alone || []).forEach(function (step) {
        step.replace('!', '').split('>').forEach(function (name) {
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
        var ends2 = step.replace('!', '').split('>');
        return node('/c/t' + i, 'Transition', {attributes: {event: step.indexOf('!') === -1 ? 'e' : '', guard: ''},
            pointers: {src: '/c/' + ends2[0], dst: '/c/' + ends2[1]}});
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
            fs.writeFileSync(file, 'import WebGMELean.Argument\nimport WebGMELean.Reach\nimport WebGMELean.Runs\n' + [program.domainModule, program.constraintsModule,
                program.generalModule].join('\n').replace(/^import .*$/gm, ''));
            var run = lean(file);
            fs.rmSync(dir, {recursive: true});
            assert.strictEqual(run.status, 0, run.log);
            assert.ok(!/sorryAx|error/.test(run.log), run.log);
        });
    });

    describe('which runs count: progress and loops', function () {
        // The runs of StatechartRuns.json with other settings, for the time of fn.
        function settings(given, fn) {
            var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'runs-'));
            var runs = JSON.parse(fs.readFileSync(path.join(THEORIES, 'StateChart', 'StatechartRuns.json'), 'utf8')).runs;
            fs.mkdirSync(path.join(dir, 'StateChart'));
            fs.writeFileSync(path.join(dir, 'StateChart', 'StatechartRuns.json'),
                JSON.stringify({scope: 'StateChart', runs: Object.assign({}, runs, given)}));
            process.env.WEBGME_LEAN_THEORIES = dir;
            try {
                return fn();
            } finally {
                process.env.WEBGME_LEAN_THEORIES = THEORIES;
                fs.rmSync(dir, {recursive: true});
            }
        }
        // init -> a, a -> a, a -> end: a run may stay at a forever. init -> a has no event.
        var waits = chart(['init>a!', 'a>a', 'a>end'], ['end']);
        var reachEnd = 'eventually active.name == "end"';

        it('keeps loops by default: a run round a circle breaks eventually, and the circle is named', function () {
            assert.deepStrictEqual(check(waits, reachEnd), ['/c/a']);
        });
        it('with loops fair, a circle that can be left does not break eventually', function () {
            assert.strictEqual(settings({loops: 'fair'}, function () { return check(waits, reachEnd); }), 'proved');
        });
        it('with loops fair, a circle that cannot be left still does, and is named', function () {
            var trapped = chart(['init>a', 'a>b', 'b>a', 'init>end'], ['end']);
            assert.deepStrictEqual(settings({loops: 'fair'}, function () { return check(trapped, reachEnd); }), ['/c/a', '/c/b']);
        });
        it('with loops dropped, runs that go on forever do not count', function () {
            assert.strictEqual(settings({loops: 'dropped'}, function () { return check(waits, reachEnd); }), 'proved');
            assert.strictEqual(settings({loops: 'dropped'}, function () { return check(waits, 'always active.name != "x"'); }), 'proved');
        });
        it('with loops dropped and no run that ends, says nothing: not shown, not holds', function () {
            var spins = chart(['init>a', 'a>a'], []);
            var found = settings({loops: 'dropped'}, function () { return check(spins, reachEnd); });
            assert.ok(/no runs are left/.test(found.notShown), JSON.stringify(found));
        });
        it('with progress forced, a run may wait where no forced step leads out, and that place is named', function () {
            assert.deepStrictEqual(settings({progress: 'forced', loops: 'fair'}, function () { return check(waits, reachEnd); }), ['/c/a']);
            assert.strictEqual(settings({progress: 'forced'}, function () {
                return check(waits, 'eventually active.name == "a"');
            }), 'proved');
            assert.deepStrictEqual(settings({progress: 'forced'}, function () {
                return check(chart(['init>a', 'a>end!'], ['end']), 'eventually active.name == "a"');
            }), ['/c/init']);
        });
        it('with progress {steps: N}, a run has at most N steps', function () {
            var line = chart(['init>a', 'a>b', 'b>end'], ['end']);
            assert.strictEqual(settings({progress: {steps: 3}}, function () { return check(line, reachEnd); }), 'proved');
            assert.deepStrictEqual(settings({progress: {steps: 2}}, function () { return check(line, reachEnd); }), ['/c/init']);
            assert.strictEqual(settings({progress: {steps: 1}}, function () { return check(line, 'never active.name == "b"'); }), 'proved');
            assert.deepStrictEqual(settings({progress: {steps: 2}}, function () { return check(line, 'never active.name == "b"'); }),
                ['/c/b']);
        });
        it('has the theorem that says what eventually means with the settings', function () {
            [{loops: 'fair'}, {loops: 'dropped'}, {progress: {steps: 2}}, {progress: 'forced'}].forEach(function (given) {
                var program = settings(given, function () { return build(waits, HEADER + 'constraint R [error]\n' + reachEnd + '\n'); });
                assert.strictEqual(program.ok, true, program.error);
                assert.ok(/every run from it reaches a State that meets the condition/.test(program.general[0].meaning));
                var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'runs-'));
                var file = path.join(dir, 'General.lean');
                fs.writeFileSync(file, 'import WebGMELean.Argument\nimport WebGMELean.Reach\nimport WebGMELean.Runs\n' +
                    [program.domainModule, program.constraintsModule, program.generalModule].join('\n').replace(/^import .*$/gm, ''));
                var run = lean(file);
                fs.rmSync(dir, {recursive: true});
                assert.strictEqual(run.status, 0, JSON.stringify(given) + run.log);
                assert.ok(!/sorryAx|error/.test(run.log), run.log);
            });
        });
        it('says what is wrong with the settings', function () {
            function said(given) {
                return settings(given, function () { return build(waits, HEADER + 'constraint R [error]\n' + reachEnd + '\n').error; });
            }
            assert.ok(/progress is "events", "forced" or \{"steps": N\}/.test(said({progress: 'sometimes'})));
            assert.ok(/loops is "kept", "fair" or "dropped"/.test(said({loops: 'never'})));
            assert.ok(/which steps are forced/.test(said({progress: 'forced', forced: null})));
            assert.ok(/attribute color, which Transition does not have/.test(said({forced: {attribute: 'color', is: ''}})));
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
