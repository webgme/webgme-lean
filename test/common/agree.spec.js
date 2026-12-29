/*eslint-env node, mocha*/
/**
 * The translation check (research/translation-check/plan.md, Task 2): for each rule, `X_agrees` proves that the generated
 * proposition holds exactly when the rule does, in the sense of lean/WebGMELean/Rules.lean, for every model that agrees
 * with the generated one where the rule reads it (`X_faithful`). Lean must accept it for every rule whose forms are
 * covered, and refuse it when the generated Lean says something else than the rule.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    guids = require('./guids'),
    leanCheck = guids(require('../../src/common/leanCheck')),
    metaLanguage = require('../../src/common/metaLanguage'),
    theories = require('../../src/common/theories');

// A node's id in Lean: the GUID that test/common/guids.js gives its path.
function gid(nodePath) {
    return '0x' + guids.guidOf(nodePath).replace(/-/g, '');
}

var LEAN_DIR = path.join(__dirname, '../../lean');
var runs = 0;

// The whole program with the agreement theorems, checked by Lean; `change` may plant a mistake in the generated Lean.
// The plugin runs the model and each of these checks as files of their own. Here they share one file, so the errors
// of the model part (rules and META rules that are broken) are marked as earlier, ahead of the line where the check starts.
function fromLine(log, file, start) {
    return String(log || '').split(file + ':').map(function (part, i) {
        var match = i && /^(\d+):(\d+): error/.exec(part);
        return match && Number(match[1]) < start ? part.replace(': error', ': earlier-error') : part;
    }).join(file + ':');
}

function agree(program, change) {
    var ns = program.namespace;
    var body = program.agreeModule.split('namespace ' + ns + '\n\n')[1].replace(new RegExp('\\nend ' + ns + '\\n$'), '');
    var prefix = 'import WebGMELean.RulesAgree\nimport WebGMELean.Parse\n' + program.source.replace(new RegExp('end ' + ns + '\\n$'), '') + '\n';
    var source = prefix + body + '\nend ' + ns + '\n';
    var file = path.join(os.tmpdir(), 'webgme-lean-agree-' + process.pid + '-' + (runs++) + '.lean');
    var run;
    fs.writeFileSync(file, change ? change(source) : source);
    run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    fs.unlinkSync(file);
    return leanCheck.agreeResults(program, fromLine(run.stdout, file, prefix.split('\n').length));
}

// Task 3: the program, then each covered rule's verdict derived from what the rule means (leanCheck.meaningModule), in one
// file. `verdicts` names the rules that hold and those that are broken; for a broken one the file proves `X_broken`.
// `change` may plant a difference in the raw model.
function meaning(program, verdicts, change) {
    var ns = program.namespace;
    var module = leanCheck.meaningModule(program, verdicts, 'Generated.Check');
    var head = module.source.split('namespace ' + ns + '\n\n')[0] + 'namespace ' + ns + '\n\n';
    var body = module.source.slice(head.length).replace(new RegExp('\nend ' + ns + '\n$'), '');
    var broken = Object.keys(verdicts).filter(function (name) { return verdicts[name] === 'broken'; }).map(function (name) {
        return 'theorem ' + name + '_broken : ¬ ' + name + ' checkedModel := by decide +kernel';
    }).join('\n');
    var before = 'import WebGMELean.RulesFacts\nimport WebGMELean.Parse\n' + program.source.replace(new RegExp('end ' + ns + '\n$'), '') + '\n' + broken +
        '\n';
    var source = before + (change ? change(body) : body) + '\nend ' + ns + '\n';
    var shift = before.split('\n').length - head.split('\n').length;
    var file = path.join(os.tmpdir(), 'webgme-lean-meaning-' + process.pid + '-' + (runs++) + '.lean');
    var run;
    fs.writeFileSync(file, source);
    run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    fs.unlinkSync(file);
    return leanCheck.meaningResults(program, verdicts, {facts: module.facts.map(function (fact) {
        return Object.assign({}, fact, {line: fact.line + shift});
    })}, fromLine(run.stdout, file, before.split('\n').length));
}

function statusOf(results) {
    var found = {};
    results.forEach(function (item) {
        found[item.constraint] = item.status;
    });
    return found;
}

function statechart() {
    var folder = path.join(__dirname, '../../examples/statechart');
    var metamodel = JSON.parse(fs.readFileSync(path.join(folder, 'metamodel.json'), 'utf8'));
    var model = JSON.parse(fs.readFileSync(path.join(folder, 'sample-model.json'), 'utf8'));
    var dsl = leanFix.generateDomainDSL(metamodel);
    var types = {};
    var text = fs.readFileSync(path.join(folder, 'constraints.wgl'), 'utf8');
    var saved = process.env.WEBGME_LEAN_THEORIES;
    var given;
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    process.env.WEBGME_LEAN_THEORIES = path.join(__dirname, '../../theories');
    given = theories.forText(text, 'StateChart');
    if (saved === undefined) {
        delete process.env.WEBGME_LEAN_THEORIES;
    } else {
        process.env.WEBGME_LEAN_THEORIES = saved;
    }
    return leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'StateChart', rootId: model.root,
        nodes: model.nodes, text: text, types: types, theories: given});
}

// A chart for rules about runs: init -> a (no event, so forced), a -> a, a -> end. `given` changes the settings of the runs.
var RUN_RULES = 'constraintset S for StateChart\nuses StatechartRuns\n' +
    'constraint A [error]\nalways active.name != "x"\n' +
    'constraint N [error]\nnever active.name == ""\n' +
    'constraint E [error]\neventually (exists e in EndState: e == active)\n' +
    'constraint F [error]\neventually active.name == "a"\n';

function runChart(given) {
    var folder = path.join(__dirname, '../../examples/statechart');
    var metamodel = JSON.parse(fs.readFileSync(path.join(folder, 'metamodel.json'), 'utf8'));
    var runsFile = path.join(__dirname, '../../theories/StateChart/StatechartRuns.json');
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'agree-runs-'));
    var dsl = leanFix.generateDomainDSL(metamodel);
    var types = {};
    var saved = process.env.WEBGME_LEAN_THEORIES;
    var given2;
    function node(id, metaType, extra) {
        return Object.assign({id: id, name: id.split('/').pop(), metaType: metaType, attributes: {name: id.split('/').pop()}, sets: {},
            pointers: {}, children: []}, extra);
    }
    function step(id, src, dst, event) {
        return node(id, 'Transition', {attributes: {name: id.split('/').pop(), event: event, guard: ''}, pointers: {src: src, dst: dst}});
    }
    var children = [node('/c/init', 'InitState'), node('/c/a', 'State'), node('/c/end', 'EndState'),
        step('/c/t0', '/c/init', '/c/a', ''), step('/c/t1', '/c/a', '/c/a', 'e'), step('/c/t2', '/c/a', '/c/end', 'e')];
    var nodes = [node('/c', 'StateChart', {children: children.map(function (item) { return item.id; })})].concat(children);
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    fs.mkdirSync(path.join(dir, 'StateChart'));
    fs.writeFileSync(path.join(dir, 'StateChart', 'StatechartRuns.json'), JSON.stringify({scope: 'StateChart',
        runs: Object.assign({}, JSON.parse(fs.readFileSync(runsFile, 'utf8')).runs, given)}));
    process.env.WEBGME_LEAN_THEORIES = dir;
    try {
        given2 = theories.forText(RUN_RULES, 'StateChart');
    } finally {
        if (saved === undefined) {
            delete process.env.WEBGME_LEAN_THEORIES;
        } else {
            process.env.WEBGME_LEAN_THEORIES = saved;
        }
        fs.rmSync(dir, {recursive: true});
    }
    return leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'StateChart', rootId: '/c',
        nodes: nodes, text: RUN_RULES, types: types, theories: given2});
}

// The settings tried, and the verdicts on the rules of runChart.
var RUN_SETTINGS = [
    {given: {}, verdicts: {A: 'holds', N: 'holds', E: 'broken', F: 'holds'}},
    {given: {loops: 'fair'}, verdicts: {A: 'holds', N: 'holds', E: 'holds', F: 'holds'}},
    {given: {progress: 'forced', loops: 'dropped'}, verdicts: {A: 'holds', N: 'holds', E: 'broken', F: 'holds'}},
    {given: {progress: {steps: 2}}, verdicts: {A: 'holds', N: 'holds', E: 'broken', F: 'holds'}}
];

// A safety argument in small: claims, evidence, links, and references that stand for a claim.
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

var RULES = [
    'constraint Backed [error]\nforall c in descendants(Claim): supported(c, Link, Evidence, Away->to)',
    'constraint BackedDirectly [error]\nforall c in descendants(Claim): supported(c, Link, Evidence)',
    'constraint NamesUnique [error]\nunique(descendants(Claim), name)',
    'constraint Coded [error]\nforall c in Claim: c.code != "" implies c.level >= 0 or c.level == 2',
    'constraint LinksSet [error]\nforall l in descendants(Link): isSet(l->dst) and l->src != null',
    'constraint SomeOpen [warning]\nexists l in descendants(Link): l->dst == null',
    'constraint Leveled [error]\nforall c in descendants(Claim) where c.level == 1: c.code == "L1"'
];

function argument() {
    var language = metaLanguage.withKeys({
        root: {path: '', name: 'ROOT'},
        concepts: {
            '/1': concept('/1', 'FCO'),
            '/c': concept('/c', 'Claim', {attributes: {code: {type: 'string', own: true}, level: {type: 'integer', own: true}}}),
            '/e': concept('/e', 'Evidence'),
            '/w': concept('/w', 'Away', {pointers: {to: to(['/c'])}}),
            '/l': concept('/l', 'Link', {pointers: {src: to(['/c']), dst: to(['/c', '/e', '/w'])}}),
            '/m': concept('/m', 'Case', {children: {min: null, max: null,
                targets: ['/c', '/e', '/w', '/l', '/m'].map(function (target) {
                    return {path: target, name: null, guid: null, min: 0, max: null};
                })}})
        }
    });
    var dsl = leanFix.generateDomainDSL({name: 'Support', rootType: 'Case', nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    function node(id, metaType, pointers, attributes) {
        // As the plugin describes a node: `name` is also among the attributes.
        return {id: id, name: id.split('/').pop(), metaType: metaType,
            attributes: Object.assign({name: id.split('/').pop()}, attributes), sets: {},
            pointers: pointers || {}, children: []};
    }
    var nodes = [node('/a/c1', 'Claim', {}, {code: 'A', level: 1}), node('/a/c2', 'Claim'), node('/a/e1', 'Evidence'),
        node('/a/w', 'Away', {to: '/a/c2'}), node('/a/l1', 'Link', {src: '/a/c1', dst: '/a/w'}),
        node('/a/l2', 'Link', {src: '/a/c2', dst: '/a/e1'}), node('/a/l3', 'Link', {src: '/a/c2', dst: null})];
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Case',
        text: 'constraintset Support for Case\n' + RULES.join('\n'),
        types: types, rootId: '/a',
        nodes: [Object.assign(node('/a', 'Case'), {children: nodes.map(function (item) { return item.id; })})].concat(nodes)
    });
}

// Components in small, as DesignBIP has them: `.parent`, `.children`, `.siblings`, `<`/`<=`/`>`/`>=`, and the text functions
// csvToStrings, isInt and stringToInt.
var KIN = [
    'constraint PortsKnown [error]\nforall d in descendants(DataOut):\n' +
        '  all(n in csvToStrings(d.ports), exists t in descendants(Transition): t.parent == d.parent and t.name == n)',
    'constraint SomePortGo [error]\nexists d in descendants(DataOut): any(n in csvToStrings(d.ports), n == "go")',
    'constraint WholeMultiplicity [error]\nforall d in descendants(DataOut): isInt(d.mult) and stringToInt(d.mult) > 0',
    'constraint SmallMultiplicity [error]\nforall d in descendants(DataOut): stringToInt(d.mult) <= 10 and 0 < stringToInt(d.mult) or ' +
        'stringToInt(d.mult) >= 11',
    'constraint OutsideLibraryNamed [error]\nforall c in descendants(Comp) where not (exists l in descendants(Lib): c.parent == l): c.name != ""',
    'constraint InLibrary [error]\nforall c in descendants(Comp): exists l in descendants(Lib): l == c.parent',
    'constraint SameParent [error]\nforall a in descendants(Transition): forall b in descendants(Transition) where a.parent == b.parent: ' +
        'a.name != b.name or a == b',
    'constraint KidsNamed [error]\nforall c in descendants(Comp): all(k in c.children, k.name != "")',
    'constraint SomeKidGo [error]\nforall c in descendants(Comp): any(k in c.children, k.name == "go")',
    'constraint HeldByComp [error]\nforall t in descendants(Transition): exists c in descendants(Comp): t in c.children',
    'constraint SiblingsDiffer [error]\nforall t in descendants(Transition): all(o in t.siblings, o.name != t.name)',
    'constraint SiblingOf [error]\nforall t in descendants(Transition): exists d in descendants(DataOut): d in t.siblings'
];

var KIN_VERDICTS = {PortsKnown: 'broken', SomePortGo: 'holds', WholeMultiplicity: 'broken', SmallMultiplicity: 'broken',
    OutsideLibraryNamed: 'holds', InLibrary: 'broken', SameParent: 'holds', KidsNamed: 'holds', SomeKidGo: 'broken',
    HeldByComp: 'holds', SiblingsDiffer: 'holds', SiblingOf: 'holds'};

function components() {
    function holder(targets) {
        return {children: {min: null, max: null, targets: targets.map(function (target) {
            return {path: target, name: null, guid: null, min: 0, max: null};
        })}};
    }
    var language = metaLanguage.withKeys({
        root: {path: '', name: 'ROOT'},
        concepts: {
            '/1': concept('/1', 'FCO'),
            '/p': concept('/p', 'Project', holder(['/l', '/k'])),
            '/l': concept('/l', 'Lib', holder(['/k'])),
            '/k': concept('/k', 'Comp', holder(['/t', '/d'])),
            '/t': concept('/t', 'Transition'),
            '/d': concept('/d', 'DataOut', {attributes: {ports: {type: 'string', own: true}, mult: {type: 'string', own: true}}})
        }
    });
    var dsl = leanFix.generateDomainDSL({name: 'Kin', rootType: 'Project', nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    var all = [];
    function node(id, metaType, attributes, children) {
        var made = {id: id, name: id.split('/').pop(), metaType: metaType, attributes: Object.assign({name: id.split('/').pop()}, attributes),
            sets: {}, pointers: {}, children: (children || []).map(function (child) { return child.id; })};
        all.push(made);
        return made;
    }
    var root = node('/a', 'Project', {}, [
        node('/a/lib', 'Lib', {}, [node('/a/lib/k0', 'Comp', {}, [node('/a/lib/k0/go', 'Transition'),
            node('/a/lib/k0/d0', 'DataOut', {ports: '', mult: '1'})])]),
        node('/a/k1', 'Comp', {}, [node('/a/k1/go', 'Transition'), node('/a/k1/stop', 'Transition'),
            node('/a/k1/d1', 'DataOut', {ports: 'go, stop', mult: ' 2'})]),
        node('/a/k2', 'Comp', {}, [node('/a/k2/run', 'Transition'), node('/a/k2/d2', 'DataOut', {ports: 'run,jump', mult: '1.5'})])
    ]);
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Project',
        text: 'constraintset Kin for Project\n' + KIN.join('\n'), types: types, rootId: root.id, nodes: all
    });
}

// Coverage in small: `one`, membership in sets (of one concept, of several, and of ids), and a pointer to several concepts.
var COVERAGE = [
    'constraint AnalyzedOnce [error]\nforall g in descendants(Log): forall h in descendants(Hazard, g):\n' +
        '  one d in descendants(Bowtie): exists k in descendants(Hazard, d): k.name == h.name',
    'constraint OneBowtieEach [error]\nforall d in descendants(Bowtie): one k in descendants(Hazard, d) where k.name == "H2": true',
    'constraint Implemented [error]\nforall b in descendants(Barrier): exists f in descendants(Fn): f in b[Implementor]',
    'constraint UsesFn [error]\nexists b in descendants(Barrier): exists f in descendants(Fn): f in b[Uses]',
    'constraint Related [error]\nexists b in descendants(Barrier): exists r in descendants(Barrier): r in b[Related]',
    'constraint OneDriver [error]\nforall a in descendants(Flow): forall b in descendants(Flow) where a->dst == b->dst: a == b',
    'constraint InputsDriven [error]\nforall i in descendants(In): exists f in descendants(Flow): f->dst == i'
];

function coverage(change) {
    var language = metaLanguage.withKeys({
        root: {path: '', name: 'ROOT'},
        concepts: {
            '/1': concept('/1', 'FCO'),
            '/g': concept('/g', 'Log', {children: {min: null, max: null,
                targets: [{path: '/h', name: null, guid: null, min: 0, max: null}]}}),
            '/h': concept('/h', 'Hazard'),
            '/d': concept('/d', 'Bowtie', {children: {min: null, max: null,
                targets: [{path: '/h', name: null, guid: null, min: 0, max: null}]}}),
            '/f': concept('/f', 'Fn'),
            '/r': concept('/r', 'Req'),
            '/x': concept('/x', 'Barrier', {sets: {Implementor: to(['/f']), Uses: to(['/f', '/r']), Related: to(['/x'])}}),
            '/i': concept('/i', 'In'),
            '/o': concept('/o', 'Out'),
            '/w': concept('/w', 'Flow', {pointers: {dst: to(['/i', '/o'])}}),
            '/m': concept('/m', 'Case', {children: {min: null, max: null,
                targets: ['/g', '/d', '/f', '/r', '/x', '/i', '/o', '/w'].map(function (target) {
                    return {path: target, name: null, guid: null, min: 0, max: null};
                })}})
        }
    });
    var dsl = leanFix.generateDomainDSL({name: 'Cover', rootType: 'Case', nodes: leanCheck.metamodelNodes(language)});
    var types = {};
    function node(id, metaType, extra) {
        return Object.assign({id: id, name: id.split('/').pop(), metaType: metaType, attributes: {name: id.split('/').pop()},
            sets: {}, pointers: {}, children: []}, extra);
    }
    function hazard(id, name) {
        return node(id, 'Hazard', {name: name, attributes: {name: name}});
    }
    var nodes = [
        node('/a/g', 'Log', {children: ['/a/g/h1', '/a/g/h2']}), hazard('/a/g/h1', 'H1'), hazard('/a/g/h2', 'H2'),
        node('/a/d1', 'Bowtie', {children: ['/a/d1/k']}), hazard('/a/d1/k', 'H1'),
        node('/a/d2', 'Bowtie', {children: ['/a/d2/k', '/a/d2/j']}), hazard('/a/d2/k', 'H2'), hazard('/a/d2/j', 'H1'),
        node('/a/f1', 'Fn'), node('/a/f2', 'Fn'), node('/a/r1', 'Req'),
        node('/a/x1', 'Barrier', {sets: {Implementor: ['/a/f1'], Uses: ['/a/r1', '/a/f2'], Related: ['/a/x2']}}),
        node('/a/x2', 'Barrier', {sets: {Implementor: [], Uses: [], Related: []}}),
        node('/a/i1', 'In'), node('/a/i2', 'In'), node('/a/o1', 'Out'),
        node('/a/w1', 'Flow', {pointers: {dst: '/a/i1'}}), node('/a/w2', 'Flow', {pointers: {dst: '/a/o1'}}),
        node('/a/w3', 'Flow', {pointers: {dst: '/a/i1'}})
    ];
    var top = nodes.filter(function (item) { return item.id.split('/').length === 3; });
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    nodes = [node('/a', 'Case', {children: top.map(function (item) { return item.id; })})].concat(nodes);
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Case',
        text: 'constraintset Cover for Case\n' + COVERAGE.join('\n'),
        types: types, rootId: '/a', nodes: change ? change(nodes) : nodes
    });
}

var COVERAGE_PROVED = {AnalyzedOnce: 'proved', OneBowtieEach: 'proved', Implemented: 'proved', UsesFn: 'proved',
    Related: 'proved', OneDriver: 'proved', InputsDriven: 'proved'};

describe('the translation check (X_agrees)', function () {
    this.timeout(300000);

    before(function () {
        var built = spawnSync('lake', ['build', 'WebGMELean.RulesAgree'], {cwd: LEAN_DIR, encoding: 'utf8'});
        if (built.error) {
            this.skip();
        }
        assert.strictEqual(built.status, 0, built.stdout + built.stderr);
    });

    it('proves every covered rule of the statechart example, and names why the others are not covered', function () {
        var program = statechart();
        assert.strictEqual(program.ok, true, program.error);
        assert.deepStrictEqual(statusOf(agree(program)), {
            UniqueStateNames: 'proved', InitialStateExists: 'proved', TransitionHasSource: 'proved', TransitionHasTarget: 'proved',
            NoSelfLoopOnInitial: 'proved', EndStateNoOutgoing: 'proved', StatesEntered: 'proved', NoDuplicateTransitions: 'proved',
            StatesEnteredAgain: 'not covered', AllReachable: 'not covered', OneChart: 'not covered', NoDeadEnd: 'not covered',
            LeadsSomewhere: 'proved', NamesDifferFromSiblings: 'proved', NoRunStuck: 'proved',
            RunsMeetNamedStates: 'proved'
        });
        program.agreements.filter(function (item) { return !item.covered; }).forEach(function (item) {
            assert.ok(item.reason, item.name);
        });
    });

    it('refuses the proof when the generated Lean says something else than the rule', function () {
        var program = statechart();
        var found = statusOf(agree(program, function (source) {
            // EndStateNoOutgoing, turned round: a transition must leave every end state.
            return source.replace('(((t).src != (some e)) = true)', '(((t).src == (some e)) = true)');
        }));
        assert.strictEqual(found.EndStateNoOutgoing, 'failed');
        assert.strictEqual(found.StatesEntered, 'proved');
    });

    it('reads each covered rule from the text of the rule set in Lean, and refuses when that reading differs', function () {
        var program = statechart();
        var results = agree(program);
        results.filter(function (item) { return item.status === 'proved'; }).forEach(function (item) {
            assert.strictEqual(item.parsed, item.constraint + '_parsed');
        });
        var found = agree(program, function (source) {
            // The text says what the JavaScript parser did not read: an end state must have a transition out of it.
            var at = source.indexOf('def _ruleText');
            var end = source.indexOf('\n\n', at);
            return source.slice(0, at) + source.slice(at, end).replace('t->src != e', 't->src == e') + source.slice(end);
        }).filter(function (item) { return item.constraint === 'EndStateNoOutgoing' || item.constraint === 'StatesEntered'; });
        assert.strictEqual(found[0].status, 'failed');
        assert.ok(/reads another rule from the text/.test(found[0].reason), found[0].reason);
        assert.strictEqual(found[1].status, 'proved');
    });

    it('proves supported(...) with and without a reference, unique, isSet, null, where and >=', function () {
        var program = argument();
        assert.strictEqual(program.ok, true, program.error);
        assert.deepStrictEqual(statusOf(agree(program)), {Backed: 'proved', BackedDirectly: 'proved', NamesUnique: 'proved',
            Coded: 'proved', LinksSet: 'proved', SomeOpen: 'proved', Leveled: 'proved'});
    });

    it('proves .parent, .children, .siblings, order and the text functions', function () {
        var program = components();
        var expected = {};
        assert.strictEqual(program.ok, true, program.error);
        Object.keys(KIN_VERDICTS).forEach(function (name) { expected[name] = 'proved'; });
        assert.deepStrictEqual(statusOf(agree(program)), expected);
    });

    it('refuses the proof when a text function or the parent is read differently', function () {
        var program = components();
        var swapped = statusOf(agree(program, function (source) {
            // The generated Lean asks whether the number is at least 0 where the rule says above 0.
            return source.replace('(WebGMELean.Text.stringToInt ((d).mult)) > 0)', '(WebGMELean.Text.stringToInt ((d).mult)) ≥ 0)');
        }));
        assert.strictEqual(swapped.WholeMultiplicity, 'failed');
        assert.strictEqual(swapped.SmallMultiplicity, 'proved');
    });

    it('proves one, membership in sets and pointers to several concepts', function () {
        var program = coverage();
        assert.strictEqual(program.ok, true, program.error);
        assert.deepStrictEqual(statusOf(agree(program)), COVERAGE_PROVED);
    });

    it('proves always, never and eventually over runs, with every setting of progress and loops', function () {
        RUN_SETTINGS.forEach(function (item) {
            var program = runChart(item.given);
            assert.strictEqual(program.ok, true, program.error);
            assert.deepStrictEqual(statusOf(agree(program)), {A: 'proved', N: 'proved', E: 'proved', F: 'proved'},
                JSON.stringify(item.given));
        });
    });

    it('refuses a rule about runs when the generated steps go the wrong way', function () {
        var found = statusOf(agree(runChart({loops: 'fair'}), function (source) {
            // Only in the rules themselves; the facts still say what the raw model's steps are.
            return source.split('\n').map(function (line) {
                return line.indexOf('  (WebGMELean.Runs.') === 0 ? line.split('(_c._pointers.lookup "src") (_c._pointers.lookup "dst")')
                    .join('(_c._pointers.lookup "dst") (_c._pointers.lookup "src")') : line;
            }).join('\n');
        }));
        assert.deepStrictEqual(found, {A: 'failed', N: 'failed', E: 'failed', F: 'failed'});
    });

    it('refuses supported(...) when the generated argument follows links the wrong way', function () {
        var program = argument();
        var found = statusOf(agree(program, function (source) {
            return source.split('(c._pointers.lookup "src") (c._pointers.lookup "dst")')
                .join('(c._pointers.lookup "dst") (c._pointers.lookup "src")');
        }));
        assert.strictEqual(found.Backed, 'failed');
        assert.strictEqual(found.BackedDirectly, 'failed');
        assert.strictEqual(found.NamesUnique, 'proved');
    });
});

describe('verdicts derived from what the rules mean (X_holds_by_meaning)', function () {
    this.timeout(300000);

    before(function () {
        var built = spawnSync('lake', ['build', 'WebGMELean.RulesFacts'], {cwd: LEAN_DIR, encoding: 'utf8'});
        if (built.error) {
            this.skip();
        }
        assert.strictEqual(built.status, 0, built.stdout + built.stderr);
    });

    function holding(program) {
        var verdicts = {};
        program.agreements.forEach(function (item) { verdicts[item.name] = 'holds'; });
        return verdicts;
    }

    it('derives every covered verdict of the statechart example from the model as WebGME reports it', function () {
        var program = statechart();
        var results = meaning(program, holding(program));
        var found = statusOf(results);
        program.agreements.forEach(function (item) {
            assert.strictEqual(found[item.name], item.covered ? 'proved' : 'not covered', item.name);
        });
        // About the rule that Lean reads from the text.
        results.filter(function (item) { return item.status === 'proved'; }).forEach(function (item) {
            assert.strictEqual(item.theorem, item.constraint + '_holds_from_text');
            assert.strictEqual(item.fromText, true);
        });
    });

    it('refuses when the raw model and the generated one differ: an attribute, a pointer, a node', function () {
        var program = statechart();
        var renamed = meaning(program, holding(program), function (body) {
            return body.replace('[("name", (.str "Green"))]', '[("name", (.str "Yellow"))]');
        });
        var redirected = statusOf(meaning(program, holding(program), function (body) {
            // RedToGreen leads to Yellow instead.
            return body.replace('[("dst", (.node ' + gid('/root/green') + ')), ("src", (.node ' + gid('/root/init') + '))]',
                '[("dst", (.node ' + gid('/root/yellow') + ')), ("src", (.node ' + gid('/root/init') + '))]');
        }));
        var dropped = statusOf(meaning(program, holding(program), function (body) {
            return body.replace(', ' + gid('/root/trans3') + ']', ']');
        }));
        assert.strictEqual(statusOf(renamed).UniqueStateNames, 'failed');
        assert.match(renamed.filter(function (item) { return item.constraint === 'UniqueStateNames'; })[0].reason, /_f1/);
        assert.strictEqual(statusOf(renamed).InitialStateExists, 'proved');
        assert.strictEqual(redirected.StatesEntered, 'failed');
        assert.strictEqual(redirected.TransitionHasTarget, 'proved');
        assert.strictEqual(dropped.TransitionHasSource, 'failed');
        assert.strictEqual(dropped.InitialStateExists, 'proved');
    });

    it('derives verdicts on parents, children, siblings and texts, and refuses a changed parent or text', function () {
        var program = components();
        var expected = {};
        var moved;
        var retyped;
        Object.keys(KIN_VERDICTS).forEach(function (name) { expected[name] = 'proved'; });
        assert.deepStrictEqual(statusOf(meaning(program, KIN_VERDICTS)), expected);
        moved = statusOf(meaning(program, KIN_VERDICTS, function (body) {
            // In the raw model, the transition stop of k1 sits in k2.
            return body.replace(/(\(\.str "stop"\)\)\], \[\], \[\], \(some )0x[0-9a-f]+\)/, '$1' + gid('/a/k2') + ')');
        }));
        assert.strictEqual(moved.SameParent, 'failed');
        assert.strictEqual(moved.SiblingsDiffer, 'failed');
        assert.strictEqual(moved.WholeMultiplicity, 'proved');
        retyped = statusOf(meaning(program, KIN_VERDICTS, function (body) {
            return body.replace('("ports", (.str "go, stop"))', '("ports", (.str "go, halt"))');
        }));
        assert.strictEqual(retyped.PortsKnown, 'failed');
        assert.strictEqual(retyped.SameParent, 'proved');
    });

    it('derives one, membership in sets and pointers to several concepts, and refuses a changed set', function () {
        var program = coverage();
        var verdicts = {AnalyzedOnce: 'broken', OneBowtieEach: 'broken', Implemented: 'broken', UsesFn: 'holds',
            Related: 'holds', OneDriver: 'broken', InputsDriven: 'broken'};
        var changed;
        assert.deepStrictEqual(statusOf(meaning(program, verdicts)), COVERAGE_PROVED);
        changed = statusOf(meaning(program, verdicts, function (body) {
            // The raw model lists f2 as a second implementor of x1.
            return body.replace('[("Implementor", [' + gid('/a/f1') + '])', '[("Implementor", [' + gid('/a/f1') + ', ' + gid('/a/f2') + '])');
        }));
        assert.strictEqual(changed.Implemented, 'failed');
        assert.strictEqual(changed.UsesFn, 'proved');
    });

    it('derives verdicts on runs from the model as WebGME reports it, with every setting, and refuses a changed step', function () {
        RUN_SETTINGS.forEach(function (item) {
            assert.deepStrictEqual(statusOf(meaning(runChart(item.given), item.verdicts)), {A: 'proved', N: 'proved', E: 'proved',
                F: 'proved'}, JSON.stringify(item.given));
        });
        var changed = statusOf(meaning(runChart({loops: 'fair'}), RUN_SETTINGS[1].verdicts, function (body) {
            // In the raw model, a -> end leads back to a.
            return body.replace('("dst", (.node ' + gid('/c/end') + '))', '("dst", (.node ' + gid('/c/a') + '))');
        }));
        assert.deepStrictEqual(changed, {A: 'failed', N: 'failed', E: 'failed', F: 'failed'});
    });

    it('derives supported(...) and unique, holding and broken, for a safety argument', function () {
        var program = argument();
        var verdicts = {Backed: 'broken', BackedDirectly: 'broken', NamesUnique: 'holds', Coded: 'holds', LinksSet: 'holds',
            SomeOpen: 'holds', Leveled: 'broken'};
        assert.deepStrictEqual(statusOf(meaning(program, verdicts)), {Backed: 'proved', BackedDirectly: 'proved',
            NamesUnique: 'proved', Coded: 'proved', LinksSet: 'proved', SomeOpen: 'proved', Leveled: 'proved'});
    });
});

describe('reading what Lean accepted', function () {
    it('refuses files made from another text or another model than the caller read (givenDiffers)', function () {
        var raw = require('../../src/common/leanCheck');
        var options;
        var build = leanCheck.buildProgram;
        leanCheck.buildProgram = function (given) {
            options = guids.fill(JSON.parse(JSON.stringify(Object.assign({}, given, {types: undefined}))));
            options.types = given.types;
            return build(given);
        };
        try {
            argument();
        } finally {
            leanCheck.buildProgram = build;
        }
        var held = JSON.parse(JSON.stringify({text: options.text, nodes: options.nodes, guids: options.guids}));
        held.types = options.types;
        function made(change) {
            var copy = JSON.parse(JSON.stringify(Object.assign({}, options, {types: undefined})));
            copy.types = options.types;
            return raw.buildProgram(change(copy));
        }
        assert.strictEqual(raw.givenDiffers(made(function (given) { return given; }), held), null);
        // Constraints only: the raw model holds only the nodes the rules read, and so does the copy compared with it.
        assert.strictEqual(raw.givenDiffers(made(function (given) { return Object.assign(given, {constraintsOnly: true}); }),
            Object.assign({}, held, {constraintsOnly: true, rootId: options.rootId, scopeType: options.scopeType})), null);
        // X01 of the planted mistakes: the text changed before the generator.
        assert.match(raw.givenDiffers(made(function (given) {
            given.text = given.text.replace(/==/g, '!=');
            return given;
        }), held), /text of the rule set/);
        // X02: a node left out before the generator.
        assert.match(raw.givenDiffers(made(function (given) {
            var last = given.nodes[given.nodes.length - 1].id;
            given.nodes = given.nodes.filter(function (node) { return node.id !== last; }).map(function (node) {
                return Object.assign({}, node, {children: (node.children || []).filter(function (child) { return child !== last; })});
            });
            return given;
        }), held), /model that Lean checks/);
    });

    it('does not count a theorem with an error ahead of its answer: Lean adds it, and it names no axiom', function () {
        var program = {agreements: [{name: 'R', covered: true, theorem: 'R_agrees'}, {name: 'S', covered: true, theorem: 'S_agrees'}]};
        var answers = ["'N.R_agrees' does not depend on any axioms", "'N.R_parsed' does not depend on any axioms",
            "'N.S_agrees' depends on axioms: [propext]", "'N.S_parsed' does not depend on any axioms"];
        assert.deepStrictEqual(leanCheck.agreeResults(program, answers.join('\n')).map(function (item) { return item.status; }),
            ['proved', 'proved']);
        var misread = answers.slice(0, 2).concat(['Agree.lean:40:12: error: Unknown identifier `S_rul`'], answers.slice(2));
        assert.deepStrictEqual(leanCheck.agreeResults(program, misread.join('\n')).map(function (item) { return item.status; }),
            ['proved', 'failed']);
    });
});

