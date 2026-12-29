/*eslint-env node, mocha*/
/**
 * What a rule means (lean/WebGMELean/Rules.lean, research/translation-check/plan.md Task 1): the worked
 * examples in lean/RulesExamples.lean pin down each reading rule (null and unset pointers, targets outside
 * the checked part or of a wrong type, defaults, numbers, where, supported, depth). Lean must accept every
 * one, and each must rest only on Lean's three standard axioms.
 */

var assert = require('assert'),
    fs = require('fs'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync;

var LEAN_DIR = path.join(__dirname, '../../lean');
var EXAMPLES = path.join(__dirname, 'lean/RulesExamples.lean');
var STANDARD = ['propext', 'Classical.choice', 'Quot.sound'];

describe('what a rule means (WebGMELean.Rules)', function () {
    this.timeout(600000);

    before(function () {
        if (!fs.existsSync(path.join(LEAN_DIR, 'lean-toolchain'))) {
            this.skip();
        }
        assert.strictEqual(spawnSync('lake', ['build', 'WebGMELean.Rules', 'WebGMELean.Rename'], {cwd: LEAN_DIR}).status, 0);
    });

    function accepts(file, prefix, least) {
        var source = fs.readFileSync(file, 'utf8');
        var names = (source.match(/^theorem (\w+)/gm) || []).map(function (line) { return line.split(' ')[1]; });
        var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
        // Lean breaks a long list of axioms over several lines: join them.
        var output = ((run.stdout || '') + (run.stderr || '')).replace(/,\n\s+/g, ', ');
        assert.strictEqual(run.status, 0, output);
        assert.ok(names.length >= least);
        names.forEach(function (name) {
            var line = output.split('\n').filter(function (text) {
                return text.indexOf("'" + prefix + '.' + name + "'") === 0;
            })[0];
            assert.ok(line, 'no axioms printed for ' + name);
            var axioms = (line.match(/\[(.*)\]/) || [null, ''])[1].split(',').map(function (item) {
                return item.trim();
            }).filter(Boolean);
            axioms.forEach(function (axiom) {
                assert.ok(STANDARD.indexOf(axiom) !== -1, name + ' rests on ' + axiom);
            });
        });
    }

    it('accepts every worked example, on the standard axioms only', function () {
        accepts(EXAMPLES, 'RulesExamples', 16);
    });

    it('reads rules from their text in Lean as the generator does (WebGMELean.Parse), on the standard axioms only', function () {
        assert.strictEqual(spawnSync('lake', ['build', 'WebGMELean.Parse'], {cwd: LEAN_DIR}).status, 0);
        accepts(path.join(__dirname, 'lean/ParseExamples.lean'), 'ParseExamples', 14);
    });
});
