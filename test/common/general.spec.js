/*eslint-env node, mocha*/
/**
 * What a rule amounts to for every model (docs/lean-encoding.md#for-every-model): the theorems
 * generated from the shape of a constraint, checked by Lean without any model.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck'));

var LEAN_DIR = path.join(__dirname, '../../lean');

function concept(name, extra) {
    return Object.assign({
        name: name, isAbstract: false, baseType: name === 'FCO' ? null : 'FCO', mixins: [],
        attributes: name === 'FCO' ? [{name: 'name', type: 'string'}] : [],
        pointers: [], sets: [], containments: []
    }, extra);
}

function pointer(name, target) {
    return {name: name, targetTypes: [target], min: 0, max: 1};
}

// Claims backed by Proofs through Backing arrows; Owners, Teams and Robots look after claims.
var NODES = [
    concept('FCO'), concept('Claim', {attributes: [{name: 'code', type: 'string'}]}), concept('Proof'),
    concept('Odd-/-name', {attributes: [{name: 'code', type: 'string'}]}),
    concept('Owner', {pointers: [pointer('claim', 'Claim')]}), concept('Team', {pointers: [pointer('claim', 'Claim')]}),
    concept('Robot', {pointers: [pointer('claim', 'Claim')]}),
    concept('Backing', {pointers: [pointer('src', 'FCO'), pointer('dst', 'FCO')]}),
    concept('Group', {containments: [{childType: 'Claim', min: 0, max: null}]}),
    concept('Case', {containments: ['Claim', 'Proof', 'Owner', 'Team', 'Robot', 'Backing', 'Group', 'Odd-/-name'].map(function (name) {
        return {childType: name, min: 0, max: null};
    })})
];

function build(rule) {
    var dsl = leanFix.generateDomainDSL({name: 'Case', rootType: 'Case', nodes: NODES});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    var program = leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Case', types: types, rootId: '/x',
        nodes: [{id: '/x', name: 'x', metaType: 'Case', attributes: {}, pointers: {}, sets: {}, children: []}],
        text: 'constraintset T for Case\nconstraint Rule [error]\n' + rule
    });
    assert.strictEqual(program.ok, true, program.error);
    return program;
}

function lean(program, change) {
    var text = [program.domainModule, program.constraintsModule, program.generalModule].join('\n')
        .replace(/^import .*$/gm, '');
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'general-'));
    var file = path.join(dir, 'General.lean');
    fs.writeFileSync(file, 'import WebGMELean.Coverage\nimport WebGMELean.Argument\n' + (change ? change(text) : text));
    var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    fs.rmSync(dir, {recursive: true});
    return run.stdout + run.stderr;
}

function names(rule) {
    var program = build(rule);
    var log = program.generalModule ? lean(program) : '';
    assert.ok(!/error|sorryAx/.test(log), log);
    return program.general.map(function (item) { return item.name; });
}

var OWNED = 'exists o in descendants(Owner): o->claim == c';
var TEAM = 'exists t in descendants(Team): t->claim == c';
var ROBOT = 'exists r in descendants(Robot): r->claim == c';

describe('theorems for every model (docs/lean-encoding.md#for-every-model)', function () {
    this.timeout(60000);

    it('covers a link, alone and with alternatives', function () {
        assert.deepStrictEqual(names('forall c in descendants(Claim): ' + OWNED), ['Rule_without_Owner']);
        assert.deepStrictEqual(names('forall c in descendants(Claim): (' + OWNED + ') or (' + TEAM + ') or (' + ROBOT + ')'),
            ['Rule_without_Owner', 'Rule_without_Team', 'Rule_without_Robot']);
        assert.deepStrictEqual(names('forall c in descendants(Claim): (' + OWNED + ') or ((' + TEAM + ') or c.code == "x")'),
            ['Rule_without_Owner', 'Rule_without_Team']);
        assert.deepStrictEqual(names('exists o in Owner where o->claim != null: o.name != ""'), ['Rule_without_Owner']);
    });

    it('covers support, exactly one and unique values', function () {
        assert.deepStrictEqual(names('forall c in descendants(Claim): supported(c, Backing, Proof)'), ['Rule_means', 'Rule_withdrawn']);
        assert.deepStrictEqual(names('forall c in descendants(Claim) where c.code != "": supported(c, Backing, Proof)'), ['Rule_means', 'Rule_withdrawn']);
        assert.deepStrictEqual(names('forall c in descendants(Claim): one o in descendants(Owner): o->claim == c'), ['Rule_one_Owner']);
        assert.deepStrictEqual(names('unique(descendants(Claim), code)'), ['Rule_identifies']);
    });

    it('follows nesting, conditions, implies and and', function () {
        assert.deepStrictEqual(names('forall g in descendants(Group): forall c in descendants(Claim, g) where c.code != "": ' +
            'c.name != "" implies ((' + OWNED + ') and (supported(c, Backing, Proof)) and (' + TEAM + '))'),
        ['Rule_without_Owner', 'Rule_means', 'Rule_withdrawn', 'Rule_without_Team']);
        assert.deepStrictEqual(names('(exists o in Owner: o.name == "a") and (exists o in Owner: o.name == "b")'),
            ['Rule_without_Owner', 'Rule_without_Owner_2']);
    });

    it('gives none for a shape it does not know', function () {
        assert.deepStrictEqual(names('forall c in descendants(Claim): c.code != ""'), []);
        assert.deepStrictEqual(names('not (exists o in Owner: o.name == "")'), []);
        assert.deepStrictEqual(names('count(descendants(Claim)) >= 1'), []);
    });

    it('compares a parent with a node, and says which names a concept has', function () {
        assert.deepStrictEqual(names('forall g in descendants(Group): exists c in descendants(Claim): c.parent == g'), ['Rule_without_Claim']);
        assert.throws(function () { build('forall o in descendants(Owner): o->clam != null'); }, /Owner has no pointer "clam"\. It has: claim\./);
        assert.throws(function () { build('forall c in descendants(Claim): c.cod != ""'); }, /Claim has no attribute "cod"\. It has: .*code/);
        assert.throws(function () { build('forall g in descendants(Group): isEmpty(g[children])'); }, /Group has no set "children"\. It has no sets\./);
    });

    it('keeps a concept name from ending the comment above its theorem', function () {
        var rule = 'unique(descendants(«Odd-/-name»), code)';
        assert.deepStrictEqual(names(rule), ['Rule_identifies']);
        assert.match(build(rule).general[0].source, /^\/-- [^]*Odd- \/ -name[^]*? -\/\ntheorem /);
    });

    it('rests on Lean: a wrong statement is refused', function () {
        var log = lean(build('forall c in descendants(Claim): ' + OWNED), function (text) {
            return text.replace('o ≠ _removed ∧', 'o = _removed ∧');
        });
        assert.ok(/type mismatch/i.test(log), log);
    });
});
