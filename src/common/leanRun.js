/**
 * Runs Lean: where its project is, one command with a time limit, and a folder of its own for every run.
 * Used by the CheckWithLean plugin (RequireJS) and by leanDraft.js (Node).
 *
 *   <lean>/Generated/runs/<random>/    one run: what it wrote for Lean, what Lean compiled of it, and a log per command.
 *                                      Removed when the run ends.
 *   <lean>/Generated/cache/            what does not depend on the model, by the hash of what it was made from:
 *                                      compiled modules (.olean) and answers (.json). Any run may reuse it.
 *
 * Runs do not share a file that one of them writes, so they need not wait for each other. Only the library
 * (<lean>/WebGMELean, built by Lake into <lean>/.lake) is shared, and it is built under a lock.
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
    function startRun(leanDir) {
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
                var args = (options && options.asPackage ? packageOptions(leanDir) : []).concat(options && options.args || []);
                var target = compiled(name);
                fs.rmSync(target, {force: true});
                if (options && options.keep) {
                    args.push('-o', path.relative(dir, target));
                }
                args.push(source(name));
                // Lean is started in the run's folder: elan finds the version in <lean>/lean-toolchain above it.
                return runCommand(['lean'].concat(args), dir, options && options.timeoutMs, {
                    LEAN_PATH: [path.join(dir, 'build'), path.join(leanDir, '.lake', 'build', 'lib', 'lean')].join(path.delimiter)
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
        runCommand: runCommand,
        sha256: sha256,
        withLock: withLock,
        packageOptions: packageOptions,
        buildLibrary: buildLibrary,
        cached: cached,
        keep: keep,
        startRun: startRun
    };
}));
