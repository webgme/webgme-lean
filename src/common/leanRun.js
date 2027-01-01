/**
 * Runs Lean: where its project is, one command with a time limit, and a folder of its own for every run.
 * Used by the CheckWithLean plugin (RequireJS) and by leanDraft.js (Node).
 *
 *   <lean>/Generated/runs/<random>/    one run: what it wrote for Lean, what Lean compiled of it, and a log per command.
 *                                      Removed when the run ends.
 *   <lean>/Generated/cache/            what does not depend on the model, by the hash of what it was made from:
 *                                      compiled modules (.olean) and answers (.json). Any run may reuse it.
 *   <lean>/Generated/records/<name>/   a run record left for the evidence store, which takes it into its own database
 *                                      and removes the folder (keepRecord, takeRecord). Left over: removed after a day.
 *
 * Runs do not share a file that one of them writes, so they need not wait for each other. Only the library
 * (<lean>/WebGMELean, built by Lake into <lean>/.lake) is shared, and it is built under a lock.
 *
 * Limits, from config.plugin.CheckWithLean in WebGME's configuration (settings()): the memory Lean may use and its
 * threads (Lean's -M and -j), how many Lean commands run at a time on the server (slots in <lean>/Generated/slots,
 * across WebGME's worker processes), and whether each command runs in a sandbox (bwrap, Linux): no network, an empty
 * environment, and no files but the Lean toolchain, the Lean project (read only) and the run's own folder.
 */
(function (root, factory) {
    if (typeof module === 'object' && module && module.exports) {
        module.exports = factory(require('crypto'), require('fs'), require('path'), require('child_process'));
    } else if (typeof define === 'function' && define.amd) {
        define(['crypto', 'fs', 'path', 'child_process'], factory);
    }
}(this, function (crypto, fs, path, childProcess) {
    'use strict';

    var RUNS = 'runs';
    var CACHE = 'cache';
    var RECORDS = 'records';
    // The name of a record's folder, so that a name from a message can never lead out of the records folder.
    var RECORD_NAME = /^record-[A-Za-z0-9_-]+$/;
    // A run that is this old was left behind by a process that is gone: no command may take that long.
    var STALE_MS = 24 * 60 * 60 * 1000;
    // How many files of a kind the cache keeps; the ones used longest ago go first. The types of a language are
    // counted apart from the rules, which change far more often: editing rules must not push the types out.
    var KEPT = {Domain: 12, Constraints: 24};
    var KEPT_OTHER = 200;

    /**
     * The Lean project the generated files are checked in: the app's own lean/, else the one that comes
     * with webgme-lean when the app depends on it.
     */
    function leanDirectory() {
        var candidates = [
            path.join(process.cwd(), 'lean'),
            path.join(process.cwd(), 'node_modules', 'webgme-lean', 'lean')
        ];
        var i;
        for (i = 0; i < candidates.length; i += 1) {
            if (fs.existsSync(path.join(candidates[i], 'lean-toolchain'))) {
                return candidates[i];
            }
        }
        return candidates[0];
    }

    function runCommand(args, cwd, timeoutMs, env) {
        return new Promise(function (resolve) {
            var proc;
            var stdout = '';
            var stderr = '';
            var timer;
            try {
                // A process group of its own, so that the time limit also stops the lean that lake starts.
                proc = childProcess.spawn(args[0], args.slice(1), {cwd: cwd, detached: true,
                    env: Object.assign({}, process.env, env)});
            } catch (err) {
                resolve({code: 127, stdout: '', stderr: err.message || String(err), args: args});
                return;
            }
            timer = setTimeout(function () {
                try {
                    process.kill(-proc.pid, 'SIGKILL');
                } catch (err) {
                    proc.kill('SIGKILL');
                }
            }, timeoutMs || 120000);
            proc.stdout.on('data', function (chunk) {
                stdout += chunk.toString();
            });
            proc.stderr.on('data', function (chunk) {
                stderr += chunk.toString();
            });
            proc.on('error', function (err) {
                clearTimeout(timer);
                resolve({code: 127, stdout: stdout, stderr: err.message || String(err), args: args});
            });
            proc.on('close', function (code) {
                clearTimeout(timer);
                resolve({code: code, stdout: stdout, stderr: stderr, args: args});
            });
        });
    }

    // What a server without settings gets. 16 GB: a safety argument of 9,500 elements needs 12 GB.
    var DEFAULTS = {memoryMB: 16384, threads: 0, maxParallel: 2, sandbox: false, keepRunRecords: false};
    var SLOT_WAIT_MS = 60 * 60 * 1000;

    /**
     * The limits of this server: config.plugin.CheckWithLean of WebGME's configuration over the defaults.
     *   memoryMB     the memory Lean may use, per command (Lean's -M); 0: no limit
     *   threads      Lean's threads, per command (-j); 0: as many as Lean wants
     *   maxParallel  Lean commands at a time on this server, over all checks; 0: no limit
     *   sandbox      run each command in bwrap (Linux): no network, an empty environment, only Lean's files
     *   keepRunRecords  also save each check's run record (and the error log of a failed one) in WebGME's blob
     *                storage, for download from the check's results; off: nothing is written there
     */
    function settings(gmeConfig) {
        var own = (gmeConfig && gmeConfig.plugin && gmeConfig.plugin.CheckWithLean) || {};
        var result = {};
        Object.keys(DEFAULTS).forEach(function (key) {
            result[key] = own[key] === undefined || own[key] === null ? DEFAULTS[key] : own[key];
        });
        result.sandbox = result.sandbox === true;
        result.keepRunRecords = result.keepRunRecords === true;
        ['memoryMB', 'threads', 'maxParallel'].forEach(function (key) {
            var value = Number(result[key]);
            result[key] = isFinite(value) && value > 0 ? Math.floor(value) : 0;
        });
        return result;
    }

    // Lean's own limits, as its arguments.
    function limitArgs(limits) {
        var args = [];
        if (limits && limits.memoryMB) {
            args.push('-M', String(limits.memoryMB));
        }
        if (limits && limits.threads) {
            args.push('-j', String(limits.threads));
        }
        return args;
    }

    /**
     * Runs `task` when one of `max` slots of the Lean project is free: a file <lean>/Generated/slots/<i> that holds
     * the process id of its owner. Slots work across WebGME's worker processes; a slot whose owner is gone is free.
     */
    function withSlot(leanDir, max, task) {
        var folder = path.join(leanDir, 'Generated', 'slots');
        var deadline = Date.now() + SLOT_WAIT_MS;
        if (!max) {
            return Promise.resolve().then(task);
        }

        function ownerIsGone(file) {
            try {
                process.kill(Number(fs.readFileSync(file, 'utf8')), 0);
                return false;
            } catch (err) {
                return err.code === 'ESRCH' || err.code === 'ENOENT';
            }
        }

        function acquire() {
            var i, file;
            fs.mkdirSync(folder, {recursive: true});
            for (i = 0; i < max; i += 1) {
                file = path.join(folder, String(i));
                try {
                    fs.writeFileSync(file, String(process.pid), {flag: 'wx'});
                    return Promise.resolve(file);
                } catch (err) {
                    if (err.code !== 'EEXIST') {
                        return Promise.reject(err);
                    }
                    if (ownerIsGone(file)) {
                        fs.rmSync(file, {force: true});
                        i -= 1;             // try the same slot again
                    }
                }
            }
            if (Date.now() > deadline) {
                return Promise.reject(new Error('The server had no free place for Lean for an hour (maxParallel ' + max + ').'));
            }
            return new Promise(function (resolve) {
                setTimeout(resolve, 250);
            }).then(acquire);
        }

        return acquire().then(function (file) {
            return Promise.resolve().then(task).finally(function () {
                fs.rmSync(file, {force: true});
            });
        });
    }

    // The folder of the Lean version that <lean>/lean-toolchain names, asked of elan once per Lean project.
    var prefixes = {};
    function toolchainPrefix(leanDir) {
        if (!prefixes[leanDir]) {
            prefixes[leanDir] = runCommand(['lean', '--print-prefix'], leanDir, 600000).then(function (result) {
                var prefix = result.code === 0 ? result.stdout.trim().split('\n').pop().trim() : '';
                if (!prefix) {
                    delete prefixes[leanDir];
                }
                return prefix;
            });
        }
        return prefixes[leanDir];
    }

    /**
     * `lean` with its arguments, as bwrap runs it: no network, no other processes to see, an empty environment but
     * LEAN_PATH, and no files but the system's programs and libraries, the Lean version, the Lean project (read only)
     * and the folder of the run (written). The user's home, the server's files and its settings are not there.
     */
    function sandboxed(prefix, leanDir, dir, args, env) {
        var command = ['bwrap', '--unshare-all', '--die-with-parent', '--new-session', '--clearenv',
            '--ro-bind', '/usr', '/usr'];
        ['/bin', '/lib', '/lib64', '/lib32', '/etc/ld.so.cache'].forEach(function (system) {
            command.push('--ro-bind-try', system, system);
        });
        command.push('--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp',
            '--ro-bind', prefix, prefix, '--ro-bind', leanDir, leanDir, '--bind', dir, dir, '--chdir', dir,
            '--setenv', 'PATH', path.join(prefix, 'bin'), '--setenv', 'HOME', '/tmp');
        Object.keys(env || {}).forEach(function (name) {
            command.push('--setenv', name, env[name]);
        });
        return command.concat(['--', path.join(prefix, 'bin', 'lean')], args);
    }

    function sha256(text) {
        return crypto.createHash('sha256').update(String(text || ''), 'utf8').digest('hex');
    }

    /**
     * One task at a time in a Lean project, for what writes shared files: Lake building the library.
     */
    function withLock(leanDir, task) {
        var lockPath = path.join(leanDir, 'Generated', '.lock');
        var deadline = Date.now() + 10 * 60 * 1000;

        function ownerIsGone() {
            try {
                process.kill(Number(fs.readFileSync(lockPath, 'utf8')), 0);
                return false;
            } catch (err) {
                return err.code === 'ESRCH';
            }
        }

        function acquire() {
            fs.mkdirSync(path.dirname(lockPath), {recursive: true});
            try {
                fs.writeFileSync(lockPath, String(process.pid), {flag: 'wx'});
                return Promise.resolve();
            } catch (err) {
                if (err.code !== 'EEXIST') {
                    return Promise.reject(err);
                }
            }
            if (ownerIsGone()) {
                fs.rmSync(lockPath, {force: true});
                return acquire();
            }
            if (Date.now() > deadline) {
                return Promise.reject(new Error('Another check is still building the Lean library (' + lockPath + ').'));
            }
            return new Promise(function (resolve) {
                setTimeout(resolve, 200);
            }).then(acquire);
        }

        return acquire().then(function () {
            return Promise.resolve().then(task).finally(function () {
                fs.rmSync(lockPath, {force: true});
            });
        });
    }

    /**
     * Builds modules of the library with Lake, one build at a time: Lake writes into the shared <lean>/.lake.
     * When they are built already this takes a moment.
     */
    function buildLibrary(leanDir, modules, timeoutMs) {
        return withLock(leanDir, function () {
            return runCommand(['lake', 'build'].concat(modules), leanDir, timeoutMs);
        });
    }

    function cachePath(leanDir, name) {
        return path.join(leanDir, 'Generated', CACHE, name);
    }

    // Keeps the cache from growing without end. Files in use are not harmed: a run holds links or copies of its own.
    function prune(leanDir) {
        var folder = cachePath(leanDir, '');
        var byKind = {};
        try {
            fs.readdirSync(folder).forEach(function (name) {
                // <kind>-<key>.<ext>; a file that is still being written has more after that, and is left alone.
                var kind = (/^([A-Za-z]+)-[^.]+\.(olean|json)$/.exec(name) || [])[1];
                if (kind) {
                    (byKind[kind] = byKind[kind] || []).push({name: name, used: fs.statSync(path.join(folder, name)).mtimeMs});
                }
            });
        } catch (err) {
            return;         // Another run removed a file in between; the next store prunes again.
        }
        Object.keys(byKind).forEach(function (kind) {
            byKind[kind].sort(function (a, b) { return b.used - a.used; }).slice(KEPT[kind] || KEPT_OTHER).forEach(function (file) {
                fs.rmSync(path.join(folder, file.name), {force: true});
            });
        });
    }

    // Written under another name and then renamed, so that no run reads half a file.
    function store(leanDir, name, write) {
        var target = cachePath(leanDir, name);
        var partial = target + '.' + process.pid + '.' + crypto.randomBytes(4).toString('hex');
        try {
            fs.mkdirSync(path.dirname(target), {recursive: true});
            write(partial);
            fs.renameSync(partial, target);
            prune(leanDir);
        } catch (err) {
            fs.rmSync(partial, {force: true});      // The cache only saves time: a run goes on without it.
        }
    }

    /** An answer kept from an earlier run that had the same `key`, or null. `kind` names what was asked. */
    function cached(leanDir, kind, key) {
        var file = cachePath(leanDir, kind + '-' + key + '.json');
        try {
            var value = JSON.parse(fs.readFileSync(file, 'utf8'));
            fs.utimesSync(file, new Date(), new Date());
            return value;
        } catch (err) {
            return null;
        }
    }

    function keep(leanDir, kind, key, value) {
        store(leanDir, kind + '-' + key + '.json', function (file) {
            fs.writeFileSync(file, JSON.stringify(value) + '\n');
        });
    }

    function removeStaleRuns(folder) {
        var names = [];
        try {
            names = fs.readdirSync(folder);
        } catch (err) {
            return;
        }
        names.forEach(function (name) {
            try {
                if (Date.now() - fs.statSync(path.join(folder, name)).mtimeMs > STALE_MS) {
                    fs.rmSync(path.join(folder, name), {recursive: true, force: true});
                }
            } catch (err) {
                // Its own run removed it just now.
            }
        });
    }

    // Writes {path: text} under `folder`, making the folders the paths name.
    function writeFiles(folder, files) {
        Object.keys(files).forEach(function (name) {
            var file = path.resolve(folder, name);
            if (file.indexOf(path.resolve(folder) + path.sep) !== 0) {
                throw new Error('A file of the run record is outside its folder: ' + name);
            }
            fs.mkdirSync(path.dirname(file), {recursive: true});
            fs.writeFileSync(file, files[name]);
        });
    }

    // Reads every file under `folder` as {path: text}, the paths with forward slashes.
    function readFiles(folder) {
        var out = {};
        (function walk(relative) {
            fs.readdirSync(path.join(folder, relative), {withFileTypes: true}).forEach(function (entry) {
                var name = relative ? relative + '/' + entry.name : entry.name;
                if (entry.isDirectory()) {
                    walk(name);
                } else if (entry.isFile()) {
                    out[name] = fs.readFileSync(path.join(folder, name), 'utf8');
                }
            });
        }(''));
        return out;
    }

    /**
     * Leaves a run record ({path: text}) for the evidence store, in <lean>/Generated/records/<name>, and returns the
     * name. The plugin runs in one of WebGME's worker processes and the evidence store in the server, on the same
     * machine: the folder is how the record goes from one to the other without WebGME's blob storage.
     */
    function keepRecord(leanDir, files) {
        var folder = path.join(leanDir, 'Generated', RECORDS);
        var dir;
        fs.mkdirSync(folder, {recursive: true});
        removeStaleRuns(folder);
        dir = fs.mkdtempSync(path.join(folder, 'record-'));
        try {
            writeFiles(dir, files);
        } catch (err) {
            fs.rmSync(dir, {recursive: true, force: true});
            throw err;
        }
        return path.basename(dir);
    }

    /** The run record that keepRecord left under `name`, as {path: text}; its folder is removed. */
    function takeRecord(leanDir, name) {
        var dir;
        var files;
        if (!RECORD_NAME.test(String(name || ''))) {
            throw new Error('Not the name of a run record: ' + name);
        }
        dir = path.join(leanDir, 'Generated', RECORDS, name);
        if (!fs.existsSync(dir)) {
            throw new Error('The run record ' + name + ' is not on this server. The check ran in another Lean folder ' +
                'than the evidence store looks in (' + leanDir + ').');
        }
        files = readFiles(dir);
        fs.rmSync(dir, {recursive: true, force: true});
        return files;
    }

    /**
     * The options that the package gives its modules (leanOptions in lakefile.lean), as Lean's arguments. Lake
     * passes them when it builds; a module that a run compiles as part of the package is given the same.
     */
    function packageOptions(leanDir) {
        var options = [];
        var lakefile;
        try {
            lakefile = fs.readFileSync(path.join(leanDir, 'lakefile.lean'), 'utf8');
        } catch (err) {
            return options;
        }
        lakefile.replace(/⟨`([\w.]+),\s*([\w.]+)⟩/g, function (all, name, value) {
            options.push('-D' + name + '=' + value);
        });
        return options;
    }

    /**
     * A folder of its own for one run of Lean, <lean>/Generated/runs/<random>. The generated modules keep their
     * names (Generated.Domain, ...): Lean finds the ones of this run first, through LEAN_PATH, then the library.
     * Messages name files as `Generated/Check.lean`, whatever the folder is called.
     *
     *   write(name, text)                   Generated/<name>.lean
     *   lean(name, {args, keep, timeoutMs, asPackage})
     *                                       runs Lean on it; with keep, the compiled module stays for later imports;
     *                                       with asPackage, Lean has the options that Lake gives the package's modules
     *   fetch(name, key), share(name, key)  a compiled module from, and to, the cache of the Lean project
     *   failed()                            did a command end without an answer (time limit, crash, no Lean)?
     *   files()                             what the run wrote and its logs, as {path: text}, for an error log
     *   end()                               removes the folder
     */
    function startRun(leanDir, limits) {
        var runs = path.join(leanDir, 'Generated', RUNS);
        var dir;
        var commands = [];
        var ended = false;

        fs.mkdirSync(runs, {recursive: true});
        removeStaleRuns(runs);
        dir = fs.mkdtempSync(path.join(runs, 'run-'));
        fs.mkdirSync(path.join(dir, 'Generated'));
        fs.mkdirSync(path.join(dir, 'build', 'Generated'), {recursive: true});
        fs.mkdirSync(path.join(dir, 'logs'));

        function source(name) {
            return path.join('Generated', name + '.lean');
        }

        function compiled(name) {
            return path.join(dir, 'build', 'Generated', name + '.olean');
        }

        function record(name, command, result) {
            commands.push({name: name, command: command, code: result.code});
            fs.writeFileSync(path.join(dir, 'logs', String(commands.length).padStart(2, '0') + '-' + name + '.log'),
                ['command: ' + command, 'exit: ' + (result.code === null ? 'stopped (time limit or signal)' : result.code),
                    '', '--- stdout ---', result.stdout || '', '--- stderr ---', result.stderr || ''].join('\n'));
        }

        return {
            dir: dir,
            write: function (name, text) {
                fs.writeFileSync(path.join(dir, source(name)), String(text || ''));
            },
            has: function (name) {
                return fs.existsSync(compiled(name));
            },
            lean: function (name, options) {
                var args = limitArgs(limits).concat(options && options.asPackage ? packageOptions(leanDir) : [],
                    options && options.args || []);
                var target = compiled(name);
                var env = {
                    LEAN_PATH: [path.join(dir, 'build'), path.join(leanDir, '.lake', 'build', 'lib', 'lean')].join(path.delimiter)
                };
                fs.rmSync(target, {force: true});
                if (options && options.keep) {
                    args.push('-o', path.relative(dir, target));
                }
                args.push(source(name));
                return withSlot(leanDir, limits && limits.maxParallel, function () {
                    if (!(limits && limits.sandbox)) {
                        // Lean is started in the run's folder: elan finds the version in <lean>/lean-toolchain above it.
                        return runCommand(['lean'].concat(args), dir, options && options.timeoutMs, env);
                    }
                    return toolchainPrefix(leanDir).then(function (prefix) {
                        if (!prefix) {
                            return {code: 127, stdout: '', stderr: 'Lean was not found, so it was not started in the sandbox.'};
                        }
                        return runCommand(sandboxed(prefix, leanDir, dir, args, env), dir, options && options.timeoutMs, {})
                            .then(function (result) {
                                // bwrap says why it could not start Lean on stderr, and exits with 1, which from Lean
                                // means "errors" (a broken rule). So that it never reads as a verdict: code 127.
                                if (result.code === 127 || /^bwrap: /m.test(result.stderr)) {
                                    result.code = 127;
                                    result.stderr = 'The sandbox (bwrap) did not start Lean: ' + result.stderr;
                                }
                                return result;
                            });
                    });
                }).then(function (result) {
                    result.command = 'lean ' + args.join(' ');
                    if (!ended) {
                        record(name, result.command, result);
                    }
                    return result;
                });
            },
            // A library build belongs to the run's story too: when it fails, nothing after it can work.
            library: function (modules, timeoutMs) {
                return buildLibrary(leanDir, modules, timeoutMs).then(function (result) {
                    result.command = 'lake build ' + modules.join(' ');
                    if (!ended) {
                        record('library', 'lake build ' + modules.join(' '), result);
                    }
                    return result;
                });
            },
            fetch: function (name, key) {
                var file = cachePath(leanDir, name + '-' + key + '.olean');
                try {
                    try {
                        fs.linkSync(file, compiled(name));      // A link stays good when the cache drops the file.
                    } catch (err) {
                        fs.copyFileSync(file, compiled(name));
                    }
                    fs.utimesSync(file, new Date(), new Date());
                    return true;
                } catch (err) {
                    fs.rmSync(compiled(name), {force: true});
                    return false;
                }
            },
            share: function (name, key) {
                store(leanDir, name + '-' + key + '.olean', function (file) {
                    fs.copyFileSync(compiled(name), file);
                });
            },
            fail: function (name, message) {
                commands.push({name: name, command: '', code: null});
                fs.writeFileSync(path.join(dir, 'logs', String(commands.length).padStart(2, '0') + '-' + name + '.log'), message);
            },
            failed: function () {
                // 0: no error. 1: Lean reported errors, which is how it says that a rule is broken or not valid.
                return commands.some(function (item) { return item.code !== 0 && item.code !== 1; });
            },
            files: function () {
                var found = {};
                ['Generated', 'logs'].forEach(function (folder) {
                    fs.readdirSync(path.join(dir, folder)).sort().forEach(function (name) {
                        found[folder + '/' + name] = fs.readFileSync(path.join(dir, folder, name), 'utf8');
                    });
                });
                return found;
            },
            end: function () {
                ended = true;
                fs.rmSync(dir, {recursive: true, force: true});
            }
        };
    }

    return {
        leanDirectory: leanDirectory,
        settings: settings,
        limitArgs: limitArgs,
        withSlot: withSlot,
        sandboxed: sandboxed,
        runCommand: runCommand,
        sha256: sha256,
        withLock: withLock,
        packageOptions: packageOptions,
        buildLibrary: buildLibrary,
        cached: cached,
        keep: keep,
        keepRecord: keepRecord,
        takeRecord: takeRecord,
        startRun: startRun
    };
}));
