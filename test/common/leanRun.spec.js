/*eslint-env node, mocha*/
/**
 * A folder of its own for every run of Lean, and what runs share (src/common/leanRun.js): compiled modules and
 * answers that do not depend on the model, by the hash of what they were made from.
 */
'use strict';

var assert = require('assert');
var fs = require('fs');
var path = require('path');
var leanRun = require('../../src/common/leanRun');

var LEAN_DIR = path.join(__dirname, '../../lean');
var CACHE = path.join(LEAN_DIR, 'Generated', 'cache');

describe('leanRun: a folder for every run', function () {
    this.timeout(120000);

    var key = 'test-' + process.pid + '-' + Date.now();
    var open = [];

    function start() {
        var run = leanRun.startRun(LEAN_DIR);
        open.push(run);
        return run;
    }

    afterEach(function () {
        open.splice(0).forEach(function (run) { run.end(); });
        if (fs.existsSync(CACHE)) {
            fs.readdirSync(CACHE).filter(function (name) { return name.indexOf(key) !== -1; }).forEach(function (name) {
                fs.rmSync(path.join(CACHE, name));
            });
        }
    });

    it('is under Generated/runs of the Lean project, and is removed at the end', function () {
        var run = start();
        assert.strictEqual(path.dirname(run.dir), path.join(LEAN_DIR, 'Generated', 'runs'));
        assert.ok(fs.statSync(run.dir).isDirectory());
        run.end();
        assert.strictEqual(fs.existsSync(run.dir), false);
    });

    it('compiles a module that a later one of the same run imports, and names files without the folder', async function () {
        var run = start();
        run.write('Domain', 'def answer : Nat := 42\n');
        run.write('Check', 'import Generated.Domain\ntheorem right : answer = 42 := by decide\n#print axioms right\n' +
            'theorem wrong : answer = 41 := by decide\n');
        var domain = await run.lean('Domain', {keep: true});
        assert.strictEqual(domain.code, 0, domain.stdout + domain.stderr);
        assert.ok(run.has('Domain'));
        var check = await run.lean('Check', {args: ['-DmaxErrors=0'], keep: true});
        assert.strictEqual(check.code, 1);
        assert.match(check.stdout, /'right' does not depend on any axioms/);
        assert.match(check.stdout, /^Generated\/Check\.lean:4:\d+: error/m);
        assert.strictEqual(run.has('Check'), false, 'Lean keeps no module of a file with errors');
        // An error of Lean is an answer, not a failure of the run.
        assert.strictEqual(run.failed(), false);
    });

    it('keeps two runs at the same time apart, though their modules have the same names', async function () {
        var runs = [start(), start()];
        runs.forEach(function (run, index) {
            run.write('Domain', 'def answer : Nat := ' + index + '\n');
            run.write('Check', 'import Generated.Domain\n#eval answer\n');
        });
        await Promise.all(runs.map(function (run) { return run.lean('Domain', {keep: true}); }));
        var said = await Promise.all(runs.map(function (run) { return run.lean('Check'); }));
        assert.deepStrictEqual(said.map(function (lean) { return lean.stdout.trim(); }), ['0', '1']);
    });

    it('gives a compiled module to a later run by its key', async function () {
        var first = start();
        first.write('Domain', 'def answer : Nat := 7\n');
        assert.strictEqual(first.fetch('Domain', key), false, 'nothing is there yet');
        assert.strictEqual((await first.lean('Domain', {keep: true})).code, 0);
        first.share('Domain', key);
        first.end();

        var second = start();
        assert.strictEqual(second.fetch('Domain', key), true);
        second.write('Check', 'import Generated.Domain\n#eval answer\n');
        assert.strictEqual((await second.lean('Check')).stdout.trim(), '7');
        assert.strictEqual(second.fetch('Domain', key + '-other'), false);
    });

    it('gives a module of the package the options that Lake gives it', async function () {
        assert.deepStrictEqual(leanRun.packageOptions(LEAN_DIR), ['-Dpp.unicode.fun=true', '-DautoImplicit=false']);
        var run = start();
        // With autoImplicit, Lean takes the unknown `n` for an argument it may add itself.
        run.write('Domain', 'def first (xs : List n) : Nat := xs.length\n');
        assert.strictEqual((await run.lean('Domain')).code, 0);
        var strict = await run.lean('Domain', {asPackage: true});
        assert.strictEqual(strict.code, 1);
        assert.match(strict.command, /^lean -Dpp\.unicode\.fun=true -DautoImplicit=false Generated\/Domain\.lean$/);
    });

    it('keeps an answer by its key', function () {
        assert.strictEqual(leanRun.cached(LEAN_DIR, 'answer', key), null);
        leanRun.keep(LEAN_DIR, 'answer', key, {results: [1, 2]});
        assert.deepStrictEqual(leanRun.cached(LEAN_DIR, 'answer', key), {results: [1, 2]});
        assert.strictEqual(leanRun.cached(LEAN_DIR, 'other', key), null);
    });

    it('keeps the answers used last, and lets go of the oldest', function () {
        var kind = 'pruned';
        var count;
        for (count = 0; count < 205; count += 1) {
            leanRun.keep(LEAN_DIR, kind, key + count, {n: count});
            // The first is read again and again: it is in use, so it stays.
            fs.utimesSync(path.join(CACHE, kind + '-' + key + '0.json'), new Date(), new Date(Date.now() + 1000));
        }
        var left = fs.readdirSync(CACHE).filter(function (name) { return name.indexOf(kind + '-') === 0; });
        assert.strictEqual(left.length, 200);
        assert.deepStrictEqual(leanRun.cached(LEAN_DIR, kind, key + '0'), {n: 0});
        assert.strictEqual(leanRun.cached(LEAN_DIR, kind, key + '1'), null);
    });

    it('says when a command ended without an answer, and hands over what it wrote and the logs', async function () {
        var run = start();
        run.write('Check', 'theorem t : 1 = 1 := rfl\n');
        var stopped = await run.lean('Check', {timeoutMs: 1});
        assert.strictEqual(stopped.code, null);
        assert.strictEqual(run.failed(), true);
        var files = run.files();
        assert.strictEqual(files['Generated/Check.lean'], 'theorem t : 1 = 1 := rfl\n');
        assert.match(files['logs/01-Check.log'], /^command: lean Generated\/Check\.lean\nexit: stopped/);
    });
});
