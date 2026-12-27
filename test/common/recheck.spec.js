/*eslint-env node, mocha*/

var assert = require('assert'),
    path = require('path'),
    recheck = require('../../src/common/recheck');

describe('recheck', function () {
    var evidence = {
        projectId: 'guest+Demo', commitHash: '#1', nodeName: 'Box', nodePath: '/1',
        structure: [{name: 'GuidsUnique', verdict: 'holds', theorem: 'Structure_GuidsUnique'}],
        theorems: [
            {name: '_kids_faithful_0', kind: 'generator', status: 'proved'},
            {name: 'A_holds', kind: 'constraint', status: 'proved'},
            {name: 'B_holds', kind: 'constraint', status: 'failed', refutedBy: 'B_broken', locatedBy: ['B_broken_at']},
            {name: 'C_holds', kind: 'constraint', status: 'failed'},
            {name: '_Box_child_type_holds', kind: 'meta', status: 'unknown'}
        ],
        translation: [{constraint: 'A', status: 'proved', theorem: 'A_agrees', parsed: 'A_parsed'},
            {constraint: 'B', status: 'failed', theorem: 'B_agrees'}],
        general: [{constraint: 'A', name: 'A_means', meaning: 'For every model.', status: 'proved'}],
        meaning: [{constraint: 'A', status: 'proved', theorem: 'A_holds_from_text'}]
    };

    it('claims the theorem behind each verdict that has one, and nothing that was not proved', function () {
        assert.deepStrictEqual(recheck.claims(evidence).map(function (item) { return item.theorem; }), [
            'Structure_GuidsUnique', '_kids_faithful_0', 'A_holds', 'B_broken', 'B_broken_at', 'A_agrees', 'A_parsed',
            'A_means', 'A_holds_from_text'
        ]);
    });

    it('lays out the Lean project as it ran, with the claims and the script', function () {
        var files = recheck.files({
            leanDir: path.join(__dirname, '../../lean'), evidence: evidence, namespaces: ['Demo', null],
            modules: {Domain: 'namespace Demo\nend Demo\n', Constraints: 'import Generated.Domain\n', Verdict: 'import Generated.Constraints\n'}
        });
        ['recheck/lakefile.lean', 'recheck/lean-toolchain', 'recheck/WebGMELean/Rules.lean', 'recheck/Generated/Domain.lean',
            'recheck/Generated/Verdict.lean', 'recheck/recheck.sh', 'recheck/README.md'].forEach(function (name) {
            assert.ok(files[name], name);
        });
        assert.strictEqual(files['recheck/modules.txt'], 'Verdict\n');
        assert.strictEqual(files['recheck/namespaces.txt'], 'Demo\n');
        assert.match(files['recheck/claims.tsv'], /^B_broken\tB is broken$/m);
        assert.match(files['recheck/README.md'], /guest\+Demo, commit #1, element Box/);
    });
});
