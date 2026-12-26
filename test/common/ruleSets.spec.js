/*eslint-env node, mocha*/
/**
 * Rule sets that travel with libraries (docs/libraries.md): each library's rules get the project's concept keys and the
 * library's name in front of their own names, and only the sets for the checked model are joined.
 */
describe('rule sets of libraries', function () {
    var assert = require('assert'),
        ruleSets = require('../../src/common/ruleSets'),
        constraintCheck = require('../../src/common/constraintCheck');

    // Two libraries that both have a Context; the project writes them with their full names (docs/naming.md).
    var concepts = {
        '/1/a': {name: 'GSN_Model', fullyQualifiedName: 'ALC.SEAM.GSN_Model', key: 'GSN_Model'},
        '/2/d': {name: 'File', fullyQualifiedName: 'ALC.File', guid: 'aaaaaaaa-0000-0000-0000-000000000001', key: 'ALC.File#aaaaaaaa'},
        '/2/e': {name: 'File', fullyQualifiedName: 'ALC.File', guid: 'bbbbbbbb-0000-0000-0000-000000000002', key: 'ALC.File#bbbbbbbb'},
        '/1/b': {name: 'Goal', fullyQualifiedName: 'ALC.SEAM.Goal', key: 'Goal'},
        '/1/c': {name: 'Context', fullyQualifiedName: 'ALC.SEAM.Context', key: 'ALC.SEAM.Context'},
        '/2/a': {name: 'Context', fullyQualifiedName: 'ALC.Context', key: 'ALC.Context'},
        '/2/b': {name: 'Hazard', fullyQualifiedName: 'ALC.Hazard', key: 'Hazard'},
        '/2/c': {name: 'Modeling', fullyQualifiedName: 'ALC.Modeling', key: 'Modeling'}
    };

    it('gives a library\'s concept keys the project\'s keys', function () {
        assert.deepStrictEqual(ruleSets.keysOf(concepts, 'ALC.SEAM'),
            {GSN_Model: 'GSN_Model', Goal: 'Goal', Context: 'ALC.SEAM.Context'});
        // Seen from ALC, its own Context and SEAM's share the name: the library project writes them with SEAM's prefix.
        assert.deepStrictEqual(ruleSets.keysOf(concepts, 'ALC'), {
            GSN_Model: 'GSN_Model', Goal: 'Goal', 'SEAM.Context': 'ALC.SEAM.Context', Context: 'ALC.Context',
            Hazard: 'Hazard', Modeling: 'Modeling', 'File#aaaaaaaa': 'ALC.File#aaaaaaaa', 'File#bbbbbbbb': 'ALC.File#bbbbbbbb'});
    });

    it('joins the sets for the checked model, with prefixed names and the project\'s keys', function () {
        var seam = 'constraintset GsnRules for GSN_Model\n' +
            'define named(x) = x.name != ""\n' +
            'constraint GoalsNamed [error]\nforall g in Goal: named(g)\n' +
            'constraint ContextsNamed [error]\nforall c in Context: c.Context != ""\n';
        var alc = 'constraintset Hazards for Modeling\nconstraint HazardsNamed [error]\nforall h in descendants(Hazard): h.name != ""\n';
        var joined = ruleSets.join('constraintset Own for GSN_Model\nconstraint Mine [error]\ntrue\n',
            [{library: 'ALC.SEAM', text: seam}, {library: 'ALC', text: alc}], concepts, 'GSN_Model');

        assert.strictEqual(joined.own, true);
        assert.deepStrictEqual(joined.included.map(function (set) { return set.library; }), ['ALC.SEAM']);
        assert.deepStrictEqual(joined.skipped.map(function (set) { return [set.library, set.scope]; }), [['ALC', 'Modeling']]);
        assert.deepStrictEqual(joined.included[0].rules, [
            {name: 'GoalsNamed', as: 'SEAM__GoalsNamed'}, {name: 'ContextsNamed', as: 'SEAM__ContextsNamed'}]);
        var parsed = constraintCheck.parseText(joined.text);
        assert.strictEqual(parsed.scope, 'GSN_Model');
        assert.deepStrictEqual(parsed.constraints.map(function (rule) { return rule.name; }),
            ['Mine', 'SEAM__GoalsNamed', 'SEAM__ContextsNamed']);
        assert.deepStrictEqual(parsed.defines.map(function (define) { return define.name; }), ['SEAM__named']);
        // The concept Context is renamed; the attribute Context after `.` is not.
        assert.match(joined.text, /forall c in «ALC\.SEAM\.Context»: c\.Context != ""/);
        assert.match(joined.text, /forall g in Goal: SEAM__named\(g\)/);
    });

    it('checks a library\'s rules alone when the project has none for the model', function () {
        var joined = ruleSets.join('constraintset Own for Hazard\n', [{library: 'ALC',
            text: 'constraintset H for Modeling\nconstraint A [error]\ntrue\n'}], concepts, 'Modeling');
        assert.strictEqual(joined.own, false);
        assert.deepStrictEqual(constraintCheck.parseText(joined.text).constraints.map(function (rule) { return rule.name; }),
            ['ALC__A']);
        assert.strictEqual(constraintCheck.parseText(joined.text).scope, 'Modeling');
    });

    it('leaves the project\'s text as it is when no library brings rules', function () {
        var own = 'constraintset Own for Goal\nconstraint Mine [error]\ntrue\n';
        assert.strictEqual(ruleSets.join(own, [], concepts, 'Goal').text, own);
    });

    it('reads several rule sets from one library and takes those for the checked model', function () {
        var text = '// Rules of ALC.\nconstraintset Hazards for Modeling\nconstraint A [error]\ntrue\n\n' +
            'constraintset Goals for GSN_Model\nconstraint B [error]\nforall g in Goal: g.name != ""\n';
        var joined = ruleSets.join('', [{library: 'ALC', text: text}], concepts, 'GSN_Model');
        assert.deepStrictEqual(constraintCheck.parseText(joined.text).constraints.map(function (rule) { return rule.name; }),
            ['ALC__B']);
        assert.deepStrictEqual(joined.skipped.map(function (set) { return set.scope; }), ['Modeling']);
    });

    it('refuses a variable that has the name of a renamed concept', function () {
        assert.throws(function () {
            ruleSets.join('', [{library: 'ALC.SEAM',
                text: 'constraintset G for GSN_Model\nconstraint A [error]\nforall Context in Goal: Context.name != ""\n'}],
            concepts, 'GSN_Model');
        }, /names both a variable and a concept/);
    });

    it('fits a library\'s theory to the project, or says why it does not fit', function () {
        var theory = {name: 'Runs', scope: 'GSN_Model', reads: ['Goal'],
            runs: {start: 'Goal', step: 'Goal', state: {name: 'on', of: 'Context'}}};
        var keys = ruleSets.keysOf(concepts, 'ALC.SEAM');
        var fitted = ruleSets.theoryFor(theory, 'ALC.SEAM', keys);
        assert.strictEqual(fitted.runs.state.of, 'ALC.SEAM.Context');
        assert.strictEqual(theory.runs.state.of, 'Context');
        assert.throws(function () {
            ruleSets.theoryFor(Object.assign({}, theory, {reads: ['Hazard']}), 'ALC.SEAM', keys);
        }, /The theory Runs does not fit the library ALC\.SEAM: it names the concept Hazard/);
    });
    it('names the concepts that have rule sets, and whose sets they are', function () {
        var seam = 'constraintset GsnRules for GSN_Model\nconstraint A [error]\ntrue\n' +
            'constraintset Everywhere for ROOT\nconstraint B [error]\ntrue\n';
        var alc = 'constraintset Hazards for Modeling\nconstraint C [error]\ntrue\n' +
            'constraintset More for GSN_Model\nconstraint D [error]\ntrue\n';
        assert.deepStrictEqual(ruleSets.targetTypes('constraintset Own for Modeling\nconstraint E [error]\ntrue\n', '',
            [{library: 'ALC.SEAM', text: seam}, {library: 'ALC', text: alc}, {library: 'Empty', text: ''}], concepts),
        {GSN_Model: ['ALC.SEAM', 'ALC'], Modeling: ['Project', 'ALC']});
        // The project's set for ROOT names no concept; nor does an empty one.
        assert.deepStrictEqual(ruleSets.targetTypes('constraint E [error]\ntrue\n', 'ROOT', [], concepts), {});
        assert.deepStrictEqual(ruleSets.targetTypes('', 'Modeling', [], concepts), {});
    });

    it('splits a result by where its rules came from', function () {
        var evidence = {
            status: 'failed',
            librarySets: [{library: 'ALC.SEAM', rules: [{name: 'A', as: 'SEAM__A'}, {name: 'B', as: 'SEAM__B'}]},
                {library: 'ALC', rules: [{name: 'C', as: 'ALC__C'}]}],
            theorems: [
                {name: 'SEAM__A_holds', kind: 'constraint', status: 'failed', brokenBy: [{id: '/1'}, {id: '/2'}]},
                {name: 'SEAM__B_holds', kind: 'constraint', status: 'proved'},
                {name: 'ALC__C_holds', kind: 'constraint', status: 'proved'},
                {name: 'Mine_holds', kind: 'constraint', status: 'not-shown'},
                {name: '_X_child_type_holds', kind: 'meta', status: 'proved'},
                {name: '_ptr_faithful_0', kind: 'generator', status: 'proved'}
            ]
        };
        assert.deepStrictEqual(ruleSets.bySource(evidence), {
            'ALC.SEAM': {status: 'failed', broken: 2, rules: 2},
            ALC: {status: 'passed', broken: 0, rules: 1},
            Project: {status: 'error', broken: 0, rules: 1},
            Metamodel: {status: 'passed', broken: 0, rules: 1}
        });
        evidence.theorems[5].status = 'failed';
        assert.ok(Object.values(ruleSets.bySource(evidence)).every(function (entry) { return entry.status === 'error'; }));
    });
});
