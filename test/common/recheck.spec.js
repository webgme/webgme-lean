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

    // The script's reading of Lean's answers, with a stand-in for lake: names with dots come back quoted, a long axiom
    // list wraps, a failed proof rests on sorryAx, and a theorem Lean does not know is not found.
    it('accepts only claims that Lean prints with the standard axioms', function () {
        var fs = require('fs'),
            os = require('os'),
            spawnSync = require('child_process').spawnSync;
        var folder = fs.mkdtempSync(path.join(os.tmpdir(), 'webgme-lean-recheck-unit-'));
        var bin = path.join(folder, 'bin');
        fs.mkdirSync(path.join(folder, 'Generated'), {recursive: true});
        fs.mkdirSync(bin);
        fs.writeFileSync(path.join(folder, 'Generated', 'Verdict.lean'), 'import Generated.Constraints\n');
        fs.writeFileSync(path.join(bin, 'lake'), [
            '#!/usr/bin/env bash',
            '[ "$1" = build ] && exit 0',
            'echo "out/Verdict.lean:9:0: error(lean.unknownIdentifier): Unknown constant \\`Gone_holds\\`"',
            'echo "\'Demo.«_A.B.C_child_type_n_1_holds»\' depends on axioms: [propext]"',
            'echo "\'Demo.Long_holds\' depends on axioms: [propext,"',
            'echo "  Classical.choice,"',
            'echo "  Quot.sound]"',
            'echo "\'Demo.Plain_holds\' does not depend on any axioms"',
            'echo "\'Demo.Faked_broken\' depends on axioms: [propext, sorryAx]"',
            'echo "\'Demo.Faked_broken\' depends on axioms: [sorryAx]"',
            'exit 1'
        ].join('\n'));
        fs.chmodSync(path.join(bin, 'lake'), 0o755);
        var bundle = recheck.files({leanDir: path.join(__dirname, '../../lean'), evidence: {}, namespaces: ['Demo'], modules: {}});
        fs.writeFileSync(path.join(folder, 'recheck.sh'), bundle['recheck/recheck.sh']);
        fs.writeFileSync(path.join(folder, 'modules.txt'), 'Verdict\n');
        fs.writeFileSync(path.join(folder, 'namespaces.txt'), 'Demo\n');
        fs.writeFileSync(path.join(folder, 'claims.tsv'), ['_A.B.C_child_type_n_1_holds\tmeta holds', 'Long_holds\tA holds',
            'Plain_holds\tB holds', 'Faked_broken\tC is broken', 'Gone_holds\tD holds'].join('\n') + '\n');
        var run = spawnSync('bash', ['recheck.sh'], {cwd: folder, encoding: 'utf8',
            env: Object.assign({}, process.env, {PATH: bin + path.delimiter + process.env.PATH})});
        fs.rmSync(folder, {recursive: true, force: true});
        assert.strictEqual(run.status, 1, run.stdout + run.stderr);
        assert.match(run.stdout, /^ok +_A\.B\.C_child_type_n_1_holds /m);
        assert.match(run.stdout, /^ok +Long_holds /m);
        assert.match(run.stdout, /^ok +Plain_holds /m);
        assert.match(run.stdout, /^NOT ACCEPTED +Faked_broken +\(rests on sorryAx\)/m);
        assert.match(run.stdout, /^NOT FOUND +Gone_holds /m);
        assert.match(run.stdout, /3 of 5 claims rechecked/);
    });
});
