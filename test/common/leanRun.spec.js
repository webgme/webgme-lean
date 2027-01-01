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

    it('leaves a run record for the evidence store, which takes it once, by a name that stays in its folder', function () {
        var record = {'evidence.json': '{}', 'recheck/recheck.sh': 'lake build\n'};
        var name = leanRun.keepRecord(LEAN_DIR, record);
        assert.match(name, /^record-/);
        assert.deepStrictEqual(leanRun.takeRecord(LEAN_DIR, name), record);
        assert.strictEqual(fs.existsSync(path.join(LEAN_DIR, 'Generated', 'records', name)), false);
        assert.throws(function () { leanRun.takeRecord(LEAN_DIR, name); }, /not on this server/);
        assert.throws(function () { leanRun.takeRecord(LEAN_DIR, '../runs'); }, /Not the name of a run record/);
        assert.throws(function () { leanRun.keepRecord(LEAN_DIR, {'../out.txt': 'x'}); }, /outside its folder/);
    });
});

describe('leanRun: the limits of a server (config.plugin.CheckWithLean)', function () {
    this.timeout(300000);

    var open = [];
    var HAS_BWRAP = require('child_process').spawnSync('bwrap', ['--version']).status === 0;

    function start(limits) {
        var run = leanRun.startRun(LEAN_DIR, limits);
        open.push(run);
        return run;
    }

    afterEach(function () {
        open.splice(0).forEach(function (run) { run.end(); });
    });

    it('takes the settings over the defaults, and reads what is not a positive number as no limit', function () {
        assert.deepStrictEqual(leanRun.settings(null),
            {memoryMB: 16384, threads: 0, maxParallel: 2, sandbox: false, keepRunRecords: false});
        assert.deepStrictEqual(leanRun.settings({plugin: {CheckWithLean: {memoryMB: 4096, threads: 2, maxParallel: 0,
            sandbox: true, keepRunRecords: true}}}),
            {memoryMB: 4096, threads: 2, maxParallel: 0, sandbox: true, keepRunRecords: true});
        assert.deepStrictEqual(leanRun.settings({plugin: {CheckWithLean: {memoryMB: -1, threads: 'x', sandbox: 'yes',
            keepRunRecords: 1}}}), {memoryMB: 0, threads: 0, maxParallel: 2, sandbox: false, keepRunRecords: false});
        assert.deepStrictEqual(leanRun.limitArgs({memoryMB: 4096, threads: 2}), ['-M', '4096', '-j', '2']);
        assert.deepStrictEqual(leanRun.limitArgs({memoryMB: 0, threads: 0}), []);
    });

    it('runs one command at a time with one place, and frees a place whose owner is gone', async function () {
        var slots = path.join(LEAN_DIR, 'Generated', 'slots');
        var running = 0, most = 0;
        function task() {
            running += 1;
            most = Math.max(most, running);
            return new Promise(function (resolve) { setTimeout(resolve, 300); }).then(function () { running -= 1; });
        }
        fs.mkdirSync(slots, {recursive: true});
        fs.writeFileSync(path.join(slots, '0'), '999999999');       // no such process
        await Promise.all([leanRun.withSlot(LEAN_DIR, 1, task), leanRun.withSlot(LEAN_DIR, 1, task),
            leanRun.withSlot(LEAN_DIR, 1, task)]);
        assert.strictEqual(most, 1);
        assert.strictEqual(fs.existsSync(path.join(slots, '0')), false);
        running = 0; most = 0;
        await Promise.all([leanRun.withSlot(LEAN_DIR, 0, task), leanRun.withSlot(LEAN_DIR, 0, task)]);
        assert.strictEqual(most, 2);
    });

    it('stops Lean at the memory limit, with an error and not a proof', async function () {
        var run = start({memoryMB: 300});
        run.write('Check', 'def xs : List Nat := (List.range 3000).flatMap (fun i => List.range i)\n' +
            'theorem t : xs.length = 4498500 := by decide +kernel\n');
        var result = await run.lean('Check', {});
        assert.strictEqual(result.code, 1);
        assert.match(result.stdout, /excessive memory consumption/);
        assert.match(result.command, /^lean -M 300 /);
    });

    (HAS_BWRAP ? it : it.skip)('in the sandbox, compiles as before, but Lean has no network, no files beside it and no settings', async function () {
        var run = start({sandbox: true, memoryMB: 4096});
        // A file beside the Lean project, as the server's settings would be: the sandbox must not show it.
        var outside = path.join(LEAN_DIR, '..', 'package.json');
        var probe = 'def probe : IO Unit := do\n' +
            '  let net ← IO.Process.output {cmd := "/bin/sh", args := #["-c", "/usr/bin/getent hosts github.com || echo no-network"]}\n' +
            '  IO.print net.stdout\n' +
            '  IO.println (if (← System.FilePath.pathExists ' + JSON.stringify(outside) + ') then "file" else "no-file")\n' +
            '  IO.println ((← IO.getEnv "LLM_API_KEY").getD "no-key")\n' +
            '#eval probe\n';
        process.env.LLM_API_KEY = 'secret-' + process.pid;
        try {
            run.write('Types', 'def one : Nat := 1\n');
            var types = await run.lean('Types', {keep: true});
            assert.strictEqual(types.code, 0, types.stdout + types.stderr);
            run.write('Check', 'import Generated.Types\ntheorem t : one = 1 := rfl\n' + probe);
            var result = await run.lean('Check', {});
            assert.strictEqual(result.code, 0, result.stdout + result.stderr);
            assert.match(result.stdout, /no-network/);
            assert.ok(fs.existsSync(outside));
            assert.match(result.stdout, /no-file/);
            assert.match(result.stdout, /no-key/);
            assert.doesNotMatch(result.stdout, /secret-/);
        } finally {
            delete process.env.LLM_API_KEY;
        }
    });
});
