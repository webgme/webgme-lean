/*eslint-env node, mocha*/

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawn = require('child_process').spawn,
    guids = require('./guids'),
    rawLeanCheck = require('../../src/common/leanCheck'),
    leanCheck = guids(rawLeanCheck);

function leanGuid(nodePath) {
    return '0x' + guids.guidOf(nodePath).replace(/-/g, '');
}

var domain = [
    'namespace Demo',
    '',
    'structure _NodeId where',
    '  key : Nat',
    '  deriving DecidableEq, Repr',
    '',
    'def _NodeId.guid (id : _NodeId) : String :=',
    '  String.ofList ((List.range 32).foldr (fun i rest => (if i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 20 then [\'-\'] else []) ++',
    '    Nat.digitChar (id.key / 16 ^ (31 - i) % 16) :: rest) [])',
    '',
    'class _Contained (parent child : Type) where',
    '  children : parent → List child',
    '',
    'inductive _Type where',
    '  | cFCO',
    '  | cBox',
    '  | cItem',
    '  deriving DecidableEq, Repr',
    '',
    'structure FCO where',
    '  _id : _NodeId',
    '  _type : _Type',
    '  name : String',
    '  _containment : List _NodeId',
    '  _parent : Option _NodeId',
    '  _pointers : List (String × _NodeId)',
    '  deriving Repr',
    '',
    'instance : BEq FCO where',
    '  beq a b := a._id == b._id',
    '',
    'structure Item extends FCO deriving Repr',
    '',
    'instance : BEq Item where',
    '  beq a b := a._id == b._id',
    '',
    'instance : Coe Item FCO where',
    '  coe := Item.toFCO',
    '',
    'structure Box extends FCO deriving Repr',
    '',
    'instance : BEq Box where',
    '  beq a b := a._id == b._id',
    '',
    'instance : Coe Box FCO where',
    '  coe := Box.toFCO',
    '',
    'def isA (child parent : _Type) : Bool :=',
    '  match child, parent with',
    '  | .cItem, .cItem => true',
    '  | .cItem, .cFCO => true',
    '  | .cBox, .cBox => true',
    '  | .cBox, .cFCO => true',
    '  | .cFCO, .cFCO => true',
    '  | _, _ => false',
    '',
    'def allowed (parent child : _Type) : Bool :=',
    '  match parent with',
    '  | .cBox => isA child .cItem',
    '  | _ => false',
    '',
    'def countOfType (ids : List _NodeId) (want : _Type) (resolve : _NodeId → Option _Type) : Nat :=',
    '  ids.foldl (fun acc id =>',
    '    match resolve id with',
    '    | some t => if isA t want then acc + 1 else acc',
    '    | none => acc) 0',
    '',
    'def childrenAllowed (n : FCO) (resolve : _NodeId → Option _Type) : Bool :=',
    '  n._containment.all fun id =>',
    '    match resolve id with',
    '    | some t => allowed n._type t',
    '    | none => false',
    '',
    'def parentOf (n : FCO) : Option _NodeId :=',
    '  n._parent',
    '',
    'def _Box_child_type (m : Box) (resolve : _NodeId → Option _Type) : Bool :=',
    '  childrenAllowed m.toFCO resolve',
    '',
    'def _Box_Item_child_cardinality (m : Box) (resolve : _NodeId → Option _Type) : Bool :=',
    '  countOfType m._containment .cItem resolve ≥ 1',
    ''
].join('\n');

var types = {
    FCO: {name: 'FCO', baseType: null, attributes: [], pointers: [], sets: [], containments: []},
    Item: {name: 'Item', baseType: 'FCO', attributes: [], pointers: [], sets: [], containments: []},
    Box: {
        name: 'Box',
        baseType: 'FCO',
        attributes: [],
        pointers: [],
        sets: [],
        containments: [{childType: 'Item', min: 1, max: null}]
    }
};

function box(count) {
    var nodes = [{
        id: '/box',
        name: 'box',
        metaType: 'Box',
        children: [],
        attributes: {name: 'box'},
        pointers: {},
        sets: {}
    }];
    var i;
    for (i = 0; i < count; i += 1) {
        nodes[0].children.push('/item' + i);
        nodes.push({
            id: '/item' + i,
            name: 'item' + i,
            metaType: 'Item',
            children: [],
            attributes: {name: 'item' + i},
            pointers: {},
            sets: {}
        });
    }
    return nodes;
}

var text = [
    'constraintset DemoConstraints for Box',
    'constraint ExactlyOne [error]',
    'count(Item) == 1'
].join('\n');

function programFor(count, constraintText) {
    return leanCheck.buildProgram({
        domainSource: domain,
        scopeType: 'Box',
        rootId: '/box',
        nodes: box(count),
        text: constraintText || text,
        types: types
    });
}

function runLean(source) {
    var leanDir = path.join(__dirname, '../../lean');
    var filePath = path.join(os.tmpdir(), 'webgme-lean-spec-' + process.pid + '.lean');
    fs.writeFileSync(filePath, source);
    return new Promise(function (resolve) {
        var proc = spawn('lake', ['env', 'lean', filePath], {cwd: leanDir});
        var stdout = '';
        var stderr = '';
        proc.stdout.on('data', function (chunk) { stdout += chunk; });
        proc.stderr.on('data', function (chunk) { stderr += chunk; });
        proc.on('error', function (err) { resolve({code: 127, output: err.message}); });
        proc.on('close', function (code) {
            fs.unlinkSync(filePath);
            resolve({code: code, output: stderr + stdout});
        });
    });
}

describe('leanCheck', function () {
    this.timeout(120000);

    it('builds a proof for one contained item', function () {
        var program = programFor(1);
        assert.strictEqual(program.ok, true, program.error);
        assert.ok(program.source.indexOf('def checkedModel : Box :=') !== -1);
        assert.ok(program.source.indexOf('_parent := some ⟨' + leanGuid('/box') + '⟩') !== -1);
        assert.ok(program.source.indexOf('_containment := [⟨' + leanGuid('/item0') + '⟩]') !== -1);
        assert.ok(program.source.indexOf('theorem ExactlyOne_holds') !== -1);
        // META verdicts come from the META check (Generated/Meta.lean), not from theorems in the model module.
        assert.ok(program.source.indexOf('theorem _Box_Item_child_cardinality_holds') === -1);
        assert.strictEqual(program.meta, null);
        assert.ok(program.source.trim().endsWith('end Demo'));
        assert.ok(program.domainModule.indexOf('def ExactlyOne') === -1);
        assert.ok(program.domainModule.indexOf('theorem ExactlyOne_holds') === -1);
        assert.ok(program.domainModule.trim().endsWith('end Demo'));
        assert.ok(program.constraintsModule.indexOf('import Generated.Domain') === 0);
        assert.ok(/def ExactlyOne \(checked : Box\) \[_Contained Box Item\] : Prop :=/
            .test(program.constraintsModule));
        assert.ok(program.constraintsModule.indexOf('theorem ExactlyOne_holds') === -1);
        assert.ok(program.constraintsModule.trim().endsWith('end Demo'));
        assert.ok(program.modelModule.indexOf('import Generated.Constraints') === 0);
        assert.ok(program.modelModule.indexOf('def checkedModel : Box :=') !== -1);
        assert.ok(program.modelModule.indexOf('theorem ExactlyOne_holds') !== -1);
        assert.ok(program.modelModule.indexOf('def ExactlyOne (checked : Box)') === -1);
    });

    it('keeps an outer quantifier variable visible inside a nested one', function () {
        var program = leanCheck.buildProgram({
            domainSource: domain,
            scopeType: 'Box',
            rootId: '/box',
            nodes: box(2),
            text: [
                'constraintset DemoConstraints for Box',
                'constraint AtLeastTwo [error]',
                'exists e1 in Item:',
                '  exists e2 in Item:',
                '    e1 != e2'
            ].join('\n'),
            types: types
        });
        assert.strictEqual(program.ok, true, program.error);
        assert.ok(program.source.indexOf('∃ e1 ∈') !== -1);
        assert.ok(program.source.indexOf('∃ e2 ∈') !== -1);
        assert.ok(program.source.indexOf('((e1 != e2) = true)') !== -1);
    });

    it('puts a definition in place of its calls', function () {
        var program = leanCheck.buildProgram({
            domainSource: domain,
            scopeType: 'Box',
            rootId: '/box',
            nodes: box(1),
            text: 'define answer() = 1\nconstraint A [error]\ncount(Item) >= answer()',
            types: types
        });
        assert.strictEqual(program.ok, true, program.error);
        assert.ok(program.source.indexOf('.length ≥ 1') !== -1, program.source);
        // What each proof rests on is printed, so that an axiom brought by a theory is seen.
        assert.ok(program.source.indexOf('#print axioms A_holds') !== -1);
    });

    it('accepts the file in Lean when the constraint holds', function () {
        var program = programFor(1);
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        return runLean(program.source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('accepts nested existential variables in Lean', function () {
        var program = leanCheck.buildProgram({
            domainSource: domain,
            scopeType: 'Box',
            rootId: '/box',
            nodes: box(2),
            text: [
                'constraintset DemoConstraints for Box',
                'constraint AtLeastTwo [error]',
                'exists e1 in Item:',
                '  exists e2 in Item:',
                '    e1 != e2'
            ].join('\n'),
            types: types
        });
        assert.strictEqual(program.ok, true, program.error);
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        return runLean(program.source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('does not take a check that Lean gave up on for a verdict', function () {
        var program = programFor(2);
        var line = program.source.split('\n').findIndex(function (entry) {
            return entry.indexOf('theorem ExactlyOne_holds') === 0;
        }) + 1;
        var options = {
            source: program.source,
            log: '/tmp/fail.lean:' + line + ':61: error: maximum recursion depth has been reached\n',
            text: text, nodes: box(2), rootId: '/box', ok: false, finished: true, exitCode: 1
        };
        var results = leanCheck.theoremResults(options);
        assert.strictEqual(results.status, 'error');
        assert.match(results.error, /could not settle ExactlyOne.*maximum recursion depth/);
        assert.strictEqual(results.theorems.filter(function (item) {
            return item.name === 'ExactlyOne_holds';
        })[0].status, 'unknown');
        assert.match(leanCheck.diagnoseRun(options).failures[0].detail, /could not settle ExactlyOne/);
    });

    it('names the constraint that a Lean error points at', function () {
        var program = programFor(2);
        var line = program.source.split('\n').findIndex(function (entry) {
            return entry.indexOf('theorem ExactlyOne_holds') === 0;
        }) + 1;
        var diagnosis = leanCheck.diagnoseRun({
            source: program.source,
            log: '/tmp/fail.lean:' + line + ':61: error: tactic \'decide\' proved that the proposition\n' +
                '  ExactlyOne checkedModel\nis false\n',
            text: text,
            nodes: box(2),
            rootId: '/box',
            ok: false
        });
        assert.strictEqual(diagnosis.failures.length, 1);
        assert.strictEqual(diagnosis.failures[0].name, 'ExactlyOne');
        assert.match(diagnosis.failures[0].detail, /ExactlyOne does not hold/);
        assert.match(diagnosis.failures[0].detail, /count\(Item\) == 1/);
    });

    it('proves that a broken rule is broken, and where', function () {
        var rules = 'constraintset Things for Box\nconstraint One [error]\ncount(Item) == 1\n' +
            'constraint Different [error]\nunique(Item, name)\nconstraint NoTwo [error]\nforall i in Item: i.name != "two"\n' +
            'constraint Two [error]\ncount(Item) == 2';
        var program = programFor(2, rules);
        var nodes = box(2);
        var results;
        var first;
        function failed() {
            return results.theorems.filter(function (item) { return item.status === 'failed'; });
        }
        return runLean(program.source).then(function (run) {
            first = run;
            results = leanCheck.theoremResults({source: program.source, log: run.output, text: rules, nodes: nodes,
                rootId: '/box', exitCode: run.code, finished: true});
            assert.ok(failed().length > 0, run.output);
            return runLean(leanCheck.verdictModule(program, results, run.output, program.source));
        }).then(function (run) {
            var source = leanCheck.verdictModule(program, results, first.output, program.source);
            assert.strictEqual(run.code, 0, run.output);
            assert.match(source, /theorem One_broken : ¬ \(One checkedModel\)/);
            assert.match(source, /theorem Two_holds : Two checkedModel := by decide/);
            assert.strictEqual(leanCheck.noteProofs({results: results, source: source, log: run.output, finished: true}), '');
            failed().forEach(function (item) { assert.ok(item.refutedBy, item.name); });
            // A time limit, or a proof that Lean refuses, is said and not recorded as a proof.
            failed().forEach(function (item) { delete item.refutedBy; });
            assert.match(leanCheck.noteProofs({results: results, source: source, log: '', finished: false}), /did not finish/);
            assert.ok(failed().every(function (item) { return !item.refutedBy; }));
            var line = source.split('\n').findIndex(function (entry) { return entry.indexOf('theorem One_broken ') === 0; }) + 1;
            assert.strictEqual(leanCheck.noteProofs({results: results, source: source, finished: true,
                log: '/x/Verdict.lean:' + line + ':4: error: no'}), 'Lean did not accept One_broken.');
        });
    });

    it('says nothing more when every rule holds', function () {
        assert.strictEqual(leanCheck.verdictModule(programFor(1), {status: 'passed', theorems: []}, ''), '');
    });

    // Runs Lean on two items and reads the result of each constraint.
    function checkTwo(constraintText) {
        var program = programFor(2, constraintText);
        assert.strictEqual(program.ok, true, program.error);
        return runLean(program.source).then(function (run) {
            var options = {
                source: program.source, log: run.output, text: constraintText, nodes: guids.fill({nodes: box(2)}).nodes, rootId: '/box',
                exitCode: run.code, finished: true, ok: run.code === 0
            };
            return {
                diagnosis: leanCheck.diagnoseRun(options),
                theorems: leanCheck.theoremResults(options).theorems.filter(function (theorem) {
                    return theorem.kind === 'constraint';
                })
            };
        });
    }

    it('names the elements that break a constraint', function () {
        return checkTwo([
            'constraintset DemoConstraints for Box',
            'constraint NotItem1 [error]',
            'forall i in Item: i.name != "item1"',
            'constraint OnlyWhenItem0 [error]',
            'forall i in Item where i.name == "item0": i.name == "x"',
            'constraint Names [error]',
            'unique(Item, name) and (forall i in Item: i.name != "")'
        ].join('\n')).then(function (result) {
            assert.deepStrictEqual(result.theorems.map(function (theorem) {
                return [theorem.name, theorem.status, theorem.brokenBy && theorem.brokenBy.map(function (node) {
                    return {id: node.id, name: node.name, place: node.place};
                })];
            }), [
                ['NotItem1_holds', 'failed', [{id: '/item1', name: 'item1', place: 'item1'}]],
                ['OnlyWhenItem0_holds', 'failed', [{id: '/item0', name: 'item0', place: 'item0'}]],
                ['Names_holds', 'proved', undefined]
            ]);
            assert.match(result.diagnosis.failures[0].detail, /Broken by: item1\.$/);
            assert.strictEqual(/_offending/.test(result.theorems[0].message), false);
        });
    });

    it('tells apart elements whose siblings have the same name by the start of their GUID', function () {
        var text = 'constraintset D for Box\nconstraint Named [error]\nforall i in Item: i.name == "nobody"';
        var program = programFor(2, text);
        return runLean(program.source).then(function (run) {
            var nodes = guids.fill({nodes: box(2)}).nodes;
            nodes.slice(1).forEach(function (node) { node.name = 'same'; });
            var theorem = leanCheck.theoremResults({source: program.source, log: run.output, text: text, nodes: nodes,
                rootId: '/box', exitCode: run.code, finished: true, ok: run.code === 0}).theorems.filter(function (item) {
                return item.kind === 'constraint';
            })[0];
            assert.deepStrictEqual(theorem.brokenBy.map(function (node) { return [node.place, node.parent]; }), nodes.slice(1).map(function (node) {
                return ['same (' + node.guid.slice(0, 8) + ')', '/box'];
            }));
        });
    });

    it('names no element when a constraint is about the model as a whole', function () {
        return checkTwo('constraintset D for Box\nconstraint One [error]\nexists i in Item: i.name == "z"')
            .then(function (result) {
                assert.strictEqual(result.theorems[0].status, 'failed');
                assert.deepStrictEqual(result.theorems[0].brokenBy, []);
                assert.strictEqual(/Broken by/.test(result.diagnosis.failures[0].detail), false);
            });
    });

    it('names a failed containment rule and lists a proved constraint', function () {
        var source = [
            'theorem ExactlyOne_holds : ExactlyOne checkedModel = true := rfl',
            'theorem _Box_Item_child_cardinality_holds : _Box_Item_child_cardinality checkedModel resolve = true := rfl'
        ].join('\n');
        var failed = leanCheck.diagnoseRun({
            source: source,
            log: 'model.lean:2:0: error: type mismatch',
            text: text,
            nodes: box(1),
            rootId: '/box',
            ok: false
        });
        var passed = leanCheck.diagnoseRun({
            source: source,
            log: '',
            text: text,
            nodes: box(1),
            rootId: '/box',
            ok: true
        });
        assert.match(failed.failures[0].detail, /box does not have the required number of Item children/);
        assert.deepStrictEqual(failed.proved, ['ExactlyOne']);
        assert.deepStrictEqual(passed.proved, ['ExactlyOne']);
        assert.strictEqual(passed.metaChecked, 1);
    });

    it('rejects the file in Lean when the constraint fails', function () {
        var program = programFor(2);
        assert.strictEqual(program.ok, true, program.error);
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        return runLean(program.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /ExactlyOne checkedModel\n+is false/);
        });
    });

    it('reuses Domain.olean and Constraints.olean when only the instance changes', function () {
        var leanDir = path.join(__dirname, '../../lean');
        var pass = programFor(1);
        var fail = programFor(2);
        var before;
        if (!fs.existsSync(path.join(leanDir, 'lean-toolchain'))) {
            this.skip();
        }
        assert.strictEqual(pass.ok, true, pass.error);
        assert.strictEqual(fail.ok, true, fail.error);
        assert.strictEqual(pass.domainModule, fail.domainModule);
        assert.strictEqual(pass.constraintsModule, fail.constraintsModule);
        return buildModules(leanDir, pass).then(function () {
            before = oleanTimes(leanDir);
            return checkModule(leanDir, pass);
        }).then(function (first) {
            assert.strictEqual(first.code, 0, first.output);
            return buildModules(leanDir, fail);
        }).then(function () {
            assert.deepStrictEqual(oleanTimes(leanDir), before,
                'neither .olean should be rewritten when only the instance changes');
            return checkModule(leanDir, fail);
        }).then(function (second) {
            assert.notStrictEqual(second.code, 0);
            assert.match(second.output, /ExactlyOne checkedModel\n+is false/);
        });
    });

    it('reuses Domain.olean when only the constraints change', function () {
        var leanDir = path.join(__dirname, '../../lean');
        var first = programFor(2);
        var edited = programFor(2, [
            'constraintset DemoConstraints for Box',
            'constraint «At least one item» [error]',
            'count(Item) >= 1'
        ].join('\n'));
        var before;
        if (!fs.existsSync(path.join(leanDir, 'lean-toolchain'))) {
            this.skip();
        }
        assert.strictEqual(edited.ok, true, edited.error);
        assert.strictEqual(first.domainModule, edited.domainModule);
        assert.notStrictEqual(first.constraintsModule, edited.constraintsModule);
        return buildModules(leanDir, first).then(function () {
            before = oleanTimes(leanDir);
            return buildModules(leanDir, edited);
        }).then(function () {
            var after = oleanTimes(leanDir);
            assert.strictEqual(after.domain, before.domain, 'Domain.olean should be reused');
            assert.notStrictEqual(after.constraints, before.constraints, 'Constraints.olean should be rebuilt');
            return checkModule(leanDir, edited);
        }).then(function (check) {
            assert.strictEqual(check.code, 0, check.output);
        });
    });

});

// Boxes nest: an Item may sit in the checked Box or in a Box inside it.
var nestedDomain = domain
    .replace('structure Item extends FCO deriving Repr',
        'structure Item extends FCO where\n  key : String\n  weight : Float\n  deriving Repr')
    .replace("  | .cBox => isA child .cItem\n", "  | .cBox => isA child .cItem || isA child .cBox\n");

var nestedTypes = {
    FCO: types.FCO,
    Item: {
        name: 'Item',
        baseType: 'FCO',
        attributes: [{name: 'key', leanType: 'String'}, {name: 'weight', leanType: 'Float'}],
        pointers: [],
        sets: [],
        containments: []
    },
    Box: {
        name: 'Box',
        baseType: 'FCO',
        attributes: [],
        pointers: [],
        sets: [],
        containments: [{childType: 'Item', min: 1, max: null}, {childType: 'Box', min: 0, max: null}]
    }
};

// /box holds item a and box /box/sub, which holds items b and c.
function nestedBox(keys) {
    function item(id, key) {
        return {id: id, name: id.split('/').pop(), metaType: 'Item', children: [],
            attributes: {key: key}, pointers: {}, sets: {}};
    }
    return [
        {id: '/box', name: 'box', metaType: 'Box', children: ['/box/a', '/box/sub'],
            attributes: {}, pointers: {}, sets: {}},
        item('/box/a', keys[0]),
        {id: '/box/sub', name: 'sub', metaType: 'Box', children: ['/box/sub/b', '/box/sub/c'],
            attributes: {}, pointers: {}, sets: {}},
        item('/box/sub/b', keys[1]),
        item('/box/sub/c', keys[2])
    ];
}

var nestedText = [
    'constraintset DemoConstraints for Box',
    'constraint OneDirectItem [error]',
    'count(Item) == 1',
    'constraint ThreeItemsInAll [error]',
    'count(descendants(Item)) == 3',
    'constraint EveryItemKeyed [error]',
    'forall i in descendants(Item): i.key != ""',
    'constraint KeysUnique [error]',
    'unique(descendants(Item), key)'
].join('\n');

function nestedProgram(keys, constraintText) {
    return leanCheck.buildProgram({
        domainSource: nestedDomain,
        scopeType: 'Box',
        rootId: '/box',
        nodes: nestedBox(keys),
        text: constraintText || nestedText,
        types: nestedTypes
    });
}

describe('leanCheck descendants and unique', function () {
    this.timeout(120000);

    function needsLean() {
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
    }

    it('states descendants and unique as propositions', function () {
        var program = nestedProgram(['k1', 'k2', 'k3']);
        assert.strictEqual(program.ok, true, program.error);
        assert.ok(program.constraintsModule.indexOf('class _Descendants (scope node : Type)') !== -1);
        assert.ok(/def KeysUnique \(checked : Box\) \[_Descendants Box Item\] : Prop :=/
            .test(program.constraintsModule));
        assert.ok(program.constraintsModule.indexOf(
            '(List.Nodup (((_Descendants.descendants (node := Item) checked)).map fun e => e.key))') !== -1);
        assert.ok(program.constraintsModule.indexOf(
            '∀ i ∈ (_Descendants.descendants (node := Item) checked), ') !== -1);
        assert.ok(program.modelModule.indexOf('def _depth : Nat := 3') !== -1);
        assert.ok(program.modelModule.indexOf('theorem _descendants_complete') !== -1);
        assert.ok(program.modelModule.indexOf('instance : _Descendants Box Item where') !== -1);
    });

    it('leaves the program unchanged when no constraint reads descendants', function () {
        var program = programFor(1);
        assert.strictEqual(program.source.indexOf('_Descendants'), -1);
        assert.strictEqual(program.source.indexOf('_kids'), -1);
    });

    it('accepts the file in Lean when every item below the box is keyed and unique', function () {
        var program = nestedProgram(['k1', 'k2', 'k3']);
        needsLean.call(this);
        return runLean(program.source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('rejects a duplicate key that only a nested box holds', function () {
        var program = nestedProgram(['k1', 'k2', 'k2']);
        needsLean.call(this);
        return runLean(program.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /KeysUnique checkedModel\n+is false/);
            assert.doesNotMatch(result.output, /EveryItemKeyed checkedModel/);
        });
    });

    it('rejects an empty key on a nested item', function () {
        var program = nestedProgram(['k1', 'k2', '']);
        needsLean.call(this);
        return runLean(program.source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /EveryItemKeyed checkedModel\n+is false/);
        });
    });

    it('fails the depth guard when the walk would stop above the deepest node', function () {
        var program = nestedProgram(['k1', 'k2', 'k3']);
        var shallow = program.source.replace('def _depth : Nat := 3', 'def _depth : Nat := 2');
        needsLean.call(this);
        return runLean(shallow).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            // The guard names the missing level; with depth 2 the walk also loses two items.
            assert.match(result.output, /_layer _kids _depth _root = \[\]\n+is false/);
            assert.match(result.output, /ThreeItemsInAll checkedModel\n+is false/);
        });
    });

    it('fails the child-table check when a child number points at the wrong node', function () {
        var program = nestedProgram(['k1', 'k2', 'k3']);
        var table = /def _kidsTree [^\n]*\n[^\n]*\.node (\d+) \[(\d+), (\d+)\]/.exec(program.source);
        var swapped;
        needsLean.call(this);
        assert.ok(table, 'expected a _kids table in the generated program');
        // List the root's children in the opposite order: same nodes, so only the table check sees it.
        swapped = program.source.replace(table[0], table[0].replace('[' + table[2] + ', ' + table[3] + ']',
            '[' + table[3] + ', ' + table[2] + ']'));
        return runLean(swapped).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /List\.map \(fun j => \(_fco j\)\._id\) \(_kids i\) = \(_fco i\)\._containment\n+is false/);
        });
    });

    it('writes a node\'s GUID as a number that Lean prints back, and refuses a node without one', function () {
        var nodes = nestedBox(['k1', 'k2', 'k3']);
        var options = {domainSource: nestedDomain, scopeType: 'Box', rootId: '/box', nodes: nodes,
            text: nestedText, types: nestedTypes};
        var program = leanCheck.buildProgram(options);
        assert.strictEqual(program.ok, true, program.error);
        // Without the GUIDs that the plugin gives, there is no id to write.
        var bare = rawLeanCheck.buildProgram({domainSource: nestedDomain, scopeType: 'Box', rootId: '/box',
            nodes: nestedBox(['k1']), text: nestedText, types: nestedTypes});
        assert.strictEqual(bare.ok, false);
        assert.match(bare.error, /No GUID is known for the node/);
        needsLean.call(this);
        return runLean(program.source.replace(/end Demo\s*$/, 'example : checkedModel._id.guid = "' + guids.guidOf('/box') +
            '" := by decide\nexample : (_fco 1)._id.guid = "' + nodes[1].guid + '" := by decide\nend Demo\n')).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('finds every node when the model is large enough to split its lookups', function () {
        // 40 items: the id lookups split on the order of their numbers (/box/sub/i1 < /box/sub/i2 < /box/sub/i10)
        // and the numbered ones on number order; a wrong split would drop an item.
        var nodes = nestedBox(['k1', 'k2', 'k3']);
        var i;
        var program;
        for (i = 4; i <= 40; i += 1) {
            nodes[2].children.push('/box/sub/i' + i);
            nodes.push({id: '/box/sub/i' + i, name: 'i' + i, metaType: 'Item', children: [],
                attributes: {key: 'k' + i}, pointers: {}, sets: {}});
        }
        program = leanCheck.buildProgram({
            domainSource: nestedDomain,
            scopeType: 'Box',
            rootId: '/box',
            nodes: nodes,
            text: nestedText.replace('count(descendants(Item)) == 3', 'count(descendants(Item)) == 40'),
            types: nestedTypes
        });
        assert.strictEqual(program.ok, true, program.error);
        needsLean.call(this);
        return runLean(program.source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('explains a failed depth guard as a generator error', function () {
        var source = 'theorem _descendants_complete : _layer _kids _depth _root = [] := by decide';
        var diagnosis = leanCheck.diagnoseRun({
            source: source,
            log: 'model.lean:1:0: error: decide failed',
            text: nestedText,
            nodes: nestedBox(['k1', 'k2', 'k3']),
            rootId: '/box',
            ok: false
        });
        assert.strictEqual(diagnosis.failures[0].name, '_descendants_complete');
        assert.match(diagnosis.failures[0].detail, /generator error/);
        assert.strictEqual(diagnosis.metaChecked, 0);
    });

    it('refuses unique over an attribute Lean cannot compare, or one the concept lacks', function () {
        var floats = nestedProgram(['k1', 'k2', 'k3'],
            'constraintset D for Box\nconstraint W [error]\nunique(descendants(Item), weight)');
        var missing = nestedProgram(['k1', 'k2', 'k3'],
            'constraintset D for Box\nconstraint W [error]\nunique(Item, color)');
        assert.strictEqual(floats.ok, false);
        assert.match(floats.error, /cannot compare Float/);
        assert.strictEqual(missing.ok, false);
        assert.match(missing.error, /'color' is not an attribute of Item/);
    });
});

function runCommand(args, cwd) {
    return new Promise(function (resolve) {
        var proc = spawn(args[0], args.slice(1), {cwd: cwd});
        var stdout = '';
        var stderr = '';
        proc.stdout.on('data', function (chunk) { stdout += chunk; });
        proc.stderr.on('data', function (chunk) { stderr += chunk; });
        proc.on('error', function (err) { resolve({code: 127, output: err.message}); });
        proc.on('close', function (code) {
            resolve({code: code, output: stderr || stdout});
        });
    });
}

function writeIfChanged(filePath, contents) {
    var previous = fs.existsSync(filePath) ? fs.readFileSync(filePath, 'utf8') : null;
    if (previous !== contents) {
        fs.mkdirSync(path.dirname(filePath), {recursive: true});
        fs.writeFileSync(filePath, contents);
    }
}

function buildModules(leanDir, program) {
    writeIfChanged(path.join(leanDir, 'Generated/Domain.lean'), program.domainModule);
    writeIfChanged(path.join(leanDir, 'Generated/Constraints.lean'), program.constraintsModule);
    return runCommand(['lake', 'build', 'Generated.Constraints'], leanDir).then(function (build) {
        assert.strictEqual(build.code, 0, build.output);
    });
}

function checkModule(leanDir, program) {
    var checkPath = path.join(leanDir, 'Generated/Check.lean');
    fs.writeFileSync(checkPath, program.modelModule);
    return runCommand(['lake', 'env', 'lean', '-DmaxErrors=0', checkPath], leanDir);
}

function oleanTimes(leanDir) {
    var lib = path.join(leanDir, '.lake/build/lib/lean/Generated');
    return {
        domain: fs.statSync(path.join(lib, 'Domain.olean')).mtimeMs,
        constraints: fs.statSync(path.join(lib, 'Constraints.olean')).mtimeMs
    };
}

describe('theoremResults', function () {
    var source = [
        'def checkedModel : Box := {',
        '}',
        'theorem First_holds : First checkedModel := by decide',
        'theorem Second_holds : Second checkedModel := by decide'
    ].join('\n');
    var text = 'constraintset S for Box\nconstraint First [error]\n1 == 1\nconstraint Second [error]\n1 == 2';

    function results(log, exitCode, finished) {
        return leanCheck.theoremResults({
            source: source, text: text, log: log, exitCode: exitCode, finished: finished, nodes: [], rootId: '/1'
        });
    }

    function statuses(result) {
        return result.theorems.map(function (theorem) { return theorem.status; });
    }

    it('reports each theorem, also after a failed one', function () {
        var result = results('/x/Check.lean:3:40: error: tactic \'decide\' proved it is false', 1, true);
        assert.strictEqual(result.status, 'failed');
        assert.deepStrictEqual(statuses(result), ['failed', 'proved']);
        assert.strictEqual(result.theorems[1].statement, '1 == 2');
    });

    it('reports nothing as proved when a definition is broken', function () {
        var result = results('/x/Check.lean:1:5: error: unknown identifier', 1, true);
        assert.strictEqual(result.status, 'error');
        assert.deepStrictEqual(statuses(result), ['unknown', 'unknown']);
    });

    it('sees the errors that Lean names, also next to a constraint that fails', function () {
        var log = '/x/Check.lean:1:5: error(lean.invalidField): Invalid field `bar`\n' +
            '/x/Check.lean:3:40: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false';
        var result = results(log, 1, true);
        assert.strictEqual(result.status, 'error');
        assert.deepStrictEqual(statuses(result).indexOf('proved'), -1);
    });

    it('reports nothing as proved when Lean stopped at its limit of errors', function () {
        var log = '/x/Check.lean:3:40: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false\n' +
            '/x/Check.lean:3:41: error: maximum number of errors (100; from option `maxErrors`) reached, exiting';
        var result = results(log, 1, true);
        assert.strictEqual(result.status, 'error');
        assert.strictEqual(statuses(result).indexOf('proved'), -1);
    });

    it('reports nothing as proved when Lean was stopped, or failed without a reason', function () {
        assert.deepStrictEqual(statuses(results('', null, false)), ['unknown', 'unknown']);
        assert.strictEqual(results('', 1, true).status, 'error');
    });

    it('reports a clean run as passed', function () {
        assert.strictEqual(results('', 0, true).status, 'passed');
    });
});
