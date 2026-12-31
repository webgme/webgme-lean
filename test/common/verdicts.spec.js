/*eslint-env node, mocha*/
/** What a check says per rule (src/common/verdicts.js), and how the editor shows it. */

var assert = require('assert'),
    fs = require('fs'),
    path = require('path'),
    vm = require('vm'),
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    verdicts = require('../../src/common/verdicts');

var EVIDENCE = {
    error: '',
    theorems: [
        {kind: 'constraint', name: 'Fed_holds', status: 'failed', statement: 'forall i in Input: ...', brokenBy: [{id: '/1/a', guid: 'g-a', name: '<b>a</b>', place: 'Plant / <b>a</b>'}]},
        {kind: 'constraint', name: 'Named_holds', status: 'proved', statement: 's'},
        {kind: 'constraint', name: 'Deep_holds', status: 'unknown', statement: 's', message: 'maximum recursion depth'},
        {kind: 'meta', name: '_x', status: 'proved'}
    ],
    general: [
        {constraint: 'Fed', name: 'Fed_without_Flow', status: 'proved', meaning: 'Taking away one Flow breaks it.'},
        {constraint: 'Named', name: 'Named_identifies', status: 'unknown', meaning: 'Not proved.'}
    ]
};

function build(text, extra) {
    function concept(name, more) {
        return Object.assign({name: name, isAbstract: false, baseType: name === 'FCO' ? null : 'FCO', mixins: [],
            attributes: [], pointers: [], sets: [], containments: []}, more);
    }
    var dsl = leanFix.generateDomainDSL({name: 'Plant', rootType: 'Plant', nodes: [
        concept('FCO', {attributes: [{name: 'name', type: 'string'}]}),
        concept('Plant', {containments: [{childType: 'Tank', min: 0, max: null}]}), concept('Tank')
    ]});
    var types = {};
    dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
    var options = Object.assign({
        domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'Plant', types: types, rootId: '/1', text: text,
        nodes: [{id: '/1', name: 'p', metaType: 'Plant', attributes: {name: 'p'}, pointers: {}, sets: {}, children: []}]
    }, extra);
    return {options: options, program: leanCheck.buildProgram(options)};
}

// As much of the DOM as the editor's result list uses.
function Node(tag) {
    this.tag = tag;
    this.children = [];
    this.text = '';
}
Node.prototype.appendChild = function (child) { this.children.push(child); return child; };
Object.defineProperty(Node.prototype, 'textContent', {
    get: function () { return this.text + this.children.map(function (child) { return child.textContent; }).join(''); },
    set: function (text) { this.text = String(text); this.children = []; }
});
Object.defineProperty(Node.prototype, 'innerHTML', {
    set: function (html) { assert.strictEqual(html, '', 'model text must not be set as HTML'); this.text = ''; this.children = []; }
});

function render(results) {
    var Widget;
    vm.runInNewContext(fs.readFileSync(path.join(__dirname,
        '../../src/visualizers/widgets/LeanEditor/LeanEditorWidget.js'), 'utf8'), {
        define: function (names, factory) { Widget = factory(null, null, {}); },
        document: {
            createElement: function (tag) { return new Node(tag); },
            createTextNode: function (text) { var node = new Node('#text'); node.text = text; return node; }
        }
    });
    var status = new Node('div');
    assert.strictEqual(Widget.prototype._renderResults.call({}, status, results), true);
    return status;
}

describe('verdicts', function () {
    it('names what is at fault, and keeps a tool error apart from the verdict', function () {
        var items = verdicts.ofEvidence(EVIDENCE);
        assert.deepStrictEqual(items.map(function (item) { return item.name + ': ' + item.label; }),
            ['Fed: Broken at 1 element', 'Named: Holds', 'Deep: No verdict']);
        assert.deepStrictEqual(items[0].meanings, ['Taking away one Flow breaks it.']);
        assert.deepStrictEqual(items[1].meanings, []);
        assert.ok(/Tool error/.test(items[1].toolError));
        assert.strictEqual(items[0].toolError, '');
    });

    it('finds the rule that cannot be put into Lean, and gives no verdict on the others', function () {
        var built = build('constraintset S for Plant\nconstraint Good [error]\nforall t in Tank: t.name != ""\n' +
            'constraint Bad [error]\nforall t in Tank: t->nothing != null');
        assert.strictEqual(built.program.ok, false);
        var errors = leanCheck.invalidRules(built.options, built.program);
        assert.deepStrictEqual(Object.keys(errors), ['Bad']);
        assert.deepStrictEqual(verdicts.ofInvalid(leanCheck.constraintSections(built.options.text), errors)
            .map(function (item) { return item.label; }), ['No verdict', 'Not a valid rule']);
    });

    it('finds the rule that Lean refuses from the messages of Lake', function () {
        var built = build('constraintset S for Plant\nconstraint Good [error]\nforall t in Tank: t.name != ""\n' +
            'constraint Bad [error]\nforall t in Tank: t.name == 5');
        var line = built.program.constraintsModule.split('\n').findIndex(function (text) { return /^def Bad/.test(text); }) + 2;
        assert.strictEqual(built.program.ok, true, built.program.error);
        var errors = leanCheck.invalidRules(built.options, built.program,
            'error: ././././Generated/Constraints.lean:' + line + ':20: failed to synthesize\n  OfNat String 5\n');
        assert.deepStrictEqual(Object.keys(errors), ['Bad']);
        assert.ok(/wrong kind/.test(errors.Bad));
    });

    it('is shown rule by rule, as text', function () {
        var status = render({
            error: '', summary: 'All is well.', generator: [], metamodel: {checked: 3, broken: ['p: needs a Tank']},
            constraints: verdicts.ofEvidence(EVIDENCE)
        });
        var blocks = status.children.filter(function (node) { return node.tag === 'section'; })
            .map(function (node) { return node.textContent; });
        // The element is named by its place in the project; its path (/1/a) is not shown.
        assert.strictEqual(blocks[0], 'Fed: Broken at 1 elementPlant / <b>a</b>In every model: Taking away one Flow breaks it.');
        assert.ok(/^Named: HoldsTool error/.test(blocks[1]));
        assert.strictEqual(blocks[2], 'Deep: No verdictmaximum recursion depth');
        assert.strictEqual(blocks[3], 'Rules of the metamodel: 1 of 3 brokenp: needs a Tank');
        // What a language model says about it comes last and is marked.
        assert.ok(/All is well\.This text can be wrong/.test(status.textContent));
    });
});
