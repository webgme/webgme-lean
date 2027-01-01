/*globals define*/
/*eslint-env node, browser*/

/**
 * Generates Lean modules for a model instance and runs them with the toolchain in the lean/ directory. Every
 * run has a folder of its own there (leanRun.startRun), removed when it ends; the compiled domain types and
 * constraint defs are kept by the hash of their text, so repeated checks reuse them.
 */

define([
    'plugin/PluginBase',
    'text!./metadata.json',
    'webgme-lean/constraintCheck',
    'webgme-lean/metaLanguage',
    'webgme-lean/leanFix',
    'webgme-lean/leanCheck',
    'webgme-lean/leanRun',
    'webgme-lean/verdicts',
    'webgme-lean/theories',
    'webgme-lean/rawProject',
    'webgme-lean/projectStructure',
    'webgme-lean/ruleSets',
    'webgme-lean/recheck',
    'common/storage/util',
    'fs',
    'path'
], function (
    PluginBase,
    pluginMetadata,
    constraintCheck,
    metaLanguage,
    leanFix,
    leanCheck,
    leanRun,
    verdicts,
    theories,
    rawProject,
    projectStructure,
    ruleSets,
    recheck,
    storageUtils,
    fs,
    path
) {
    'use strict';

    var leanDirectory = leanRun.leanDirectory,
        sha256 = leanRun.sha256;

    // The library modules a generated module imports, besides those named. Lake has to build them before Lean reads
    // the module: Lean does not, and a fresh install has none built (Parse and Runs were missed this way).
    function libraryModules(source, named) {
        var modules = (named || []).slice();
        (String(source || '').match(/^import WebGMELean\.\S+/gm) || []).forEach(function (line) {
            var name = line.slice('import '.length);
            if (modules.indexOf(name) === -1) {
                modules.push(name);
            }
        });
        return modules;
    }

    pluginMetadata = JSON.parse(pluginMetadata);

    function CheckWithLean() {
        PluginBase.call(this);
        this.pluginMetadata = pluginMetadata;
    }

    CheckWithLean.metadata = pluginMetadata;

    CheckWithLean.prototype = Object.create(PluginBase.prototype);
    CheckWithLean.prototype.constructor = CheckWithLean;

    // The concept keys (docs/naming.md) of a node's type, its bases and mixins, nearest first.
    function typeNamesOf(core, node, keys) {
        var names = [];
        var seen = {};
        var queue = [];
        var meta = core.getMetaType(node);
        if (meta) {
            queue.push(meta);
        }
        while (queue.length) {
            var current = queue.shift();
            var path = current && core.getPath(current);
            var name;
            if (!current || seen[path]) {
                continue;
            }
            seen[path] = true;
            name = keys[path];
            if (name) {
                names.push(name);
            }
            if (core.getBase(current)) {
                queue.push(core.getBase(current));
            }
            var mixins = core.getMixinNodes(current) || {};
            Object.keys(mixins).forEach(function (mixinPath) {
                if (mixins[mixinPath]) {
                    queue.push(mixins[mixinPath]);
                }
            });
        }
        return names;
    }

    function describeNode(core, node, keys) {
        var types = typeNamesOf(core, node, keys);
        var attributes = {};
        var pointers = {};
        var sets = {};
        core.getAttributeNames(node).forEach(function (name) {
            attributes[name] = core.getAttribute(node, name);
        });
        core.getPointerNames(node).forEach(function (name) {
            if (name === 'base') {
                return;
            }
            pointers[name] = core.getPointerPath(node, name);
        });
        core.getSetNames(node).forEach(function (name) {
            sets[name] = core.getMemberPaths(node, name) || [];
        });
        return {
            id: core.getPath(node),
            guid: core.getGuid(node),
            name: core.getAttribute(node, 'name') || '',
            metaType: types[0] || '',
            types: types,
            attributes: attributes,
            pointers: pointers,
            sets: sets,
            children: core.getChildrenPaths(node) || []
        };
    }

    /**
     * The nodes a check relies on: the checked part, the nodes its pointers and sets lead to, and all their containers
     * and bases, up to the root and the FCO. Each with its GUID, the GUIDs of its container and base, and its kind, for
     * the structure check (projectStructure). `guids` gives the GUID of each of their paths.
     */
    function structureOf(core, rootNode, subtree, described) {
        var byPath = {};
        var queue = [];
        var fcoPath = core.getPath(core.getFCO(rootNode));
        function add(node) {
            var nodePath = node && core.getPath(node);
            if (node && !byPath[nodePath]) {
                byPath[nodePath] = node;
                queue.push(node);
            }
        }
        subtree.forEach(add);
        var targets = {};
        described.forEach(function (record) {
            Object.keys(record.pointers || {}).forEach(function (name) {
                if (record.pointers[name]) {
                    targets[record.pointers[name]] = true;
                }
            });
            Object.keys(record.sets || {}).forEach(function (name) {
                (record.sets[name] || []).forEach(function (member) {
                    targets[member] = true;
                });
            });
        });
        var typeOf = {};
        var names = {};
        return Promise.all(Object.keys(targets).filter(function (target) {
            return !byPath[target];
        }).map(function (target) {
            return core.loadByPath(rootNode, target);
        })).then(function (loaded) {
            loaded.forEach(add);
            // The concept of each node outside the checked part that it leads to, for the META check.
            loaded.forEach(function (node) {
                var metaType = node && core.getMetaType(node);
                if (node) {
                    typeOf[core.getPath(node)] = metaType ? core.getPath(metaType) : null;
                    names[core.getPath(node)] = core.getAttribute(node, 'name') || '';
                }
            });
            var entries = [];
            var guids = {};
            while (queue.length) {
                var node = queue.shift();
                var parent = core.getParent(node);
                var base = core.getBase(node);
                var nodePath = core.getPath(node);
                add(parent);
                add(base);
                guids[nodePath] = core.getGuid(node);
                entries.push({
                    path: nodePath,
                    guid: guids[nodePath],
                    parent: parent ? core.getGuid(parent) : null,
                    base: base ? core.getGuid(base) : null,
                    kind: !parent ? 'root' : nodePath === fcoPath ? 'fco' : core.isLibraryRoot(node) ? 'libraryRoot' : 'node'
                });
            }
            return {entries: entries, guids: guids, typeOf: typeOf, names: names};
        });
    }

    function indexTypes(definitions) {
        var types = {};
        (definitions || []).forEach(function (type) {
            types[type.name] = type;
        });
        return types;
    }

    function projectName(plugin) {
        var id = plugin.projectId || plugin.projectName || 'Domain';
        return String(id).split('+').pop() || 'Domain';
    }

    /**
     * What every compiled module and kept answer depends on besides its own text: the version of Lean and the
     * library. One hash of all of it, so a change to either makes every run start afresh.
     */
    function libraryKey(leanDir) {
        var folder = path.join(leanDir, 'WebGMELean');
        return sha256([fs.readFileSync(path.join(leanDir, 'lean-toolchain'), 'utf8')].concat(
            fs.readdirSync(folder).filter(function (name) { return /\.lean$/.test(name); }).sort().map(function (name) {
                return name + '\n' + fs.readFileSync(path.join(folder, name), 'utf8');
            })).join('\n'));
    }

    // An answer worth keeping for later runs: Lean finished (0: all proved, 1: some not), and did not stop at a limit
    // of the server (memory, time), which decides nothing. Kept, such an answer would outlive a raised limit.
    function answerToKeep(lean) {
        return (lean.code === 0 || lean.code === 1) &&
            !leanCheck.stoppedAtLimit((lean.stderr || '') + '\n' + (lean.stdout || ''));
    }

    // Builds the library modules that `source` imports, besides those named. Nothing to build is no command.
    function buildLibraryFor(run, source, named, timeoutMs) {
        var modules = libraryModules(source, named);
        return modules.length ? run.library(modules, timeoutMs) : Promise.resolve({code: 0, stdout: '', stderr: ''});
    }

    /**
     * The structure check, before any rule: GUIDs, containers and bases as WebGME's core claims to keep them
     * (projectStructure, WebGMELean.Structure). Lean runs again only when the table changed.
     */
    function runStructure(structure, run, leanDir, library) {
        var key = sha256([structure.source, library].join('\n'));
        var stored = leanRun.cached(leanDir, 'structure', key);
        var began = Date.now();
        if (stored) {
            return Promise.resolve({results: stored.results, log: stored.log, reused: true, seconds: stored.seconds || 0});
        }
        run.write('Structure', structure.source);
        return run.library(['WebGMELean.Structure']).then(function () {
            return run.lean('Structure');
        }).then(function (lean) {
            var log = (lean.stderr || '') + '\n' + (lean.stdout || '');
            var results = projectStructure.results(structure, log);
            var seconds = (Date.now() - began) / 1000;
            if (answerToKeep(lean)) {
                leanRun.keep(leanDir, 'structure', key, {results: results, log: log, seconds: seconds});
            }
            return {results: results, log: log, reused: false, seconds: seconds};
        });
    }

    /**
     * Write the three generated modules into the run's folder and check the model against them.
     *
     *   Generated/Domain.lean       the types of the META's concepts  (changes with the META)
     *   Generated/Constraints.lean  constraint defs                   (changes with the constraint text)
     *   Generated/Check.lean        the model and its theorems        (changes every run)
     *
     * Domain and Constraints do not depend on the model. Their compiled form is kept in the cache of the Lean
     * project under the hash of what it was made from, so a run compiles them only when no run before it had the
     * same META, or the same constraints. Projects keep theirs side by side.
     */
    function runIncrementalCheck(program, run, leanDir, library) {
        var domainKey = sha256([library, program.domainModule].join('\n'));
        var constraintsKey = sha256([library, program.domainModule, program.constraintsModule].join('\n'));
        var domainRebuilt = false;
        var constraintsRebuilt = false;
        var built = {stdout: '', stderr: '', commands: []};

        function result(lean, more) {
            return Object.assign({
                code: lean.code,
                stdout: built.stdout + (lean.stdout || ''),
                stderr: built.stderr + (lean.stderr || ''),
                command: built.commands.concat([lean.command]).join(' && '),
                domainRebuilt: domainRebuilt,
                constraintsRebuilt: domainRebuilt || constraintsRebuilt
            }, more);
        }

        // Is the library built as far as these modules go? Not after a fresh install, or when .lake was removed.
        function libraryBuilt(modules) {
            return modules.every(function (module) {
                return fs.existsSync(path.join.apply(path, [leanDir, '.lake', 'build', 'lib', 'lean'].concat(module.split('.'))) + '.olean');
            });
        }

        // The compiled module from the cache, or compiled now and then given to the cache. `needs` are the library
        // modules it imports: a module from the cache is of no use without them.
        function compiled(name, key, needs, prepare) {
            if (run.fetch(name, key)) {
                return libraryBuilt(needs) ? Promise.resolve(null) : run.library(needs).then(function (library) {
                    return library.code === 0 ? null : library;
                });
            }
            return prepare().then(function (library) {
                return library.code !== 0 ? library : run.lean(name, {keep: true, asPackage: true});
            }).then(function (lean) {
                if (lean.code === 0) {
                    run.share(name, key);
                    built.stdout += lean.stdout || '';
                    built.stderr += lean.stderr || '';
                    built.commands.push(lean.command);
                }
                return lean;
            });
        }

        run.write('Domain', program.domainModule);
        run.write('Constraints', program.constraintsModule);
        run.write('Check', program.modelModule);
        return compiled('Domain', domainKey, [], function () {
            domainRebuilt = true;
            return Promise.resolve({code: 0});
        }).then(function (domain) {
            if (domain && domain.code !== 0) {
                // An error in the types is not an error of a rule. Lake's form of the message keeps it from being
                // read as one (leanCheck.invalidRules reads Lean's form, of Constraints.lean).
                return result(Object.assign({}, domain, {
                    stdout: String(domain.stdout || '').replace(/^(\S*Domain\.lean:\d+:\d+:) error(\([^)]*\))?: /gm, 'error: $1 ')
                }));
            }
            return compiled('Constraints', constraintsKey, libraryModules(program.constraintsModule, []), function () {
                constraintsRebuilt = true;
                return buildLibraryFor(run, program.constraintsModule, []);
            }).then(function (constraints) {
                if (constraints && constraints.code !== 0) {
                    return result(constraints);
                }
                // All errors are wanted: each names a rule that is broken. Lean stops after 100 by default.
                return run.lean('Check', {args: ['-DmaxErrors=0'], keep: !!(program.meaning && program.keepCompiled)})
                    .then(function (lean) {
                        return result(lean, {modelChecked: true});
                    });
            });
        });
    }

    /**
     * Check the theorems that hold for every model. They depend on the constraints and the library, not
     * on the model, so Lean runs again only when one of those changed. They are no part of the verdict.
     */
    function runGeneral(program, run, leanDir, library) {
        var key;
        var stored;
        if (!program.generalModule) {
            return Promise.resolve([]);
        }
        key = sha256([program.domainModule, program.constraintsModule, program.generalModule, library].join('\n'));
        stored = leanRun.cached(leanDir, 'general', key);
        if (stored) {
            return Promise.resolve(stored.results);
        }
        run.write('General', program.generalModule);
        return buildLibraryFor(run, program.generalModule, ['WebGMELean.Coverage', 'WebGMELean.Argument', 'WebGMELean.Always',
            'WebGMELean.Network', 'WebGMELean.Reach']).then(function () {
            return run.lean('General');
        }).then(function (lean) {
            var results = leanCheck.generalResults(program, lean.stdout);
            if (answerToKeep(lean)) {
                leanRun.keep(leanDir, 'general', key, {results: results});
            }
            return results;
        });
    }

    /**
     * The translation check: each rule's generated Lean says what the rule means (leanCheck.agreeResults). Like the
     * general theorems it names no model, so Lean runs again only when the constraints or the library changed.
     */
    function runAgree(program, run, leanDir, library) {
        var key;
        var stored;
        if (!program.agreeModule) {
            return Promise.resolve(leanCheck.agreeResults(program, ''));
        }
        key = sha256([program.domainModule, program.constraintsModule, program.agreeModule, library].join('\n'));
        stored = leanRun.cached(leanDir, 'agree', key);
        if (stored) {
            return Promise.resolve(stored.results);
        }
        run.write('Agree', program.agreeModule);
        return buildLibraryFor(run, program.agreeModule, ['WebGMELean.RulesAgree']).then(function () {
            return run.lean('Agree');
        }).then(function (lean) {
            var results = leanCheck.agreeResults(program, lean.stdout);
            if (answerToKeep(lean)) {
                leanRun.keep(leanDir, 'agree', key, {results: results});
            }
            return results;
        });
    }

    /**
     * After a check that found something broken: the same model with every verdict as a theorem that Lean accepts
     * (leanCheck.verdictModule). It has a longer time limit of its own, and the verdicts stand whatever comes of it.
     */
    function runVerdict(program, results, output, run) {
        var source = leanCheck.verdictModule(program, results, output);
        if (!source) {
            return Promise.resolve(null);
        }
        run.write('Verdict', source);
        return run.lean('Verdict', {args: ['-DmaxErrors=0'], keep: !!(program.meaning && program.keepCompiled),
            timeoutMs: 300000}).then(function (lean) {
            return {
                source: source,
                error: leanCheck.noteProofs({results: results, source: source,
                    log: (lean.stderr || '') + '\n' + (lean.stdout || ''), finished: lean.code === 0 || lean.code === 1})
            };
        });
    }

    /**
     * Task 3 of the translation check: each verdict derived from what the rule means, in the model as WebGME reports
     * it (leanCheck.meaningModule). Starts from the checked model as a module: Check.lean when it had no errors,
     * else Verdict.lean, where every verdict is a theorem (Lean keeps a module only for a file without errors).
     * Like the verdict proofs, it has a time limit of its own, and the verdicts stand whatever comes of it.
     */
    function runMeaning(program, results, verdict, run) {
        var verdicts = {};
        var importName = run.has('Check') ? 'Generated.Check' : verdict && run.has('Verdict') ? 'Generated.Verdict' : null;
        var module;
        if (!program.meaning || !program.keepCompiled) {
            return Promise.resolve({results: [], source: ''});
        }
        (results.theorems || []).forEach(function (theorem) {
            if (theorem.kind === 'constraint' && /_holds$/.test(theorem.name)) {
                verdicts[theorem.name.replace(/_holds$/, '')] = theorem.status === 'proved' ? 'holds' :
                    theorem.status === 'failed' && importName === 'Generated.Verdict' ? 'broken' : null;
            }
        });
        module = importName ? leanCheck.meaningModule(program, verdicts, importName) : null;
        if (!module) {
            return Promise.resolve({results: leanCheck.meaningResults(program, verdicts, null, ''), source: ''});
        }
        run.write('Meaning', module.source);
        return buildLibraryFor(run, module.source, ['WebGMELean.RulesFacts']).then(function () {
            return run.lean('Meaning', {args: ['-DmaxErrors=0'], timeoutMs: 300000});
        }).then(function (lean) {
            var log = (lean.stderr || '') + '\n' + (lean.stdout || '');
            return {results: leanCheck.meaningResults(program, verdicts, module, log), source: module.source, log: log};
        });
    }

    /**
     * The META check (lean/WebGMELean/Metamodel.lean): the tables as a module of their own, an evaluation that finds
     * each node's violations, then one theorem per node that states exactly those, checked by the kernel. The
     * results are theorem results of kind 'meta' (leanCheck.metaResults).
     */
    function runMetaCheck(program, run, nodesById) {
        var modules;
        var theorems;
        if (!program.meta) {
            return Promise.resolve(null);
        }
        modules = leanCheck.metaModules(program);
        run.write('MetaFacts', modules.facts);
        run.write('MetaEval', modules.eval);
        return run.library(['WebGMELean.Metamodel'], 900000).then(function (library) {
            return library.code !== 0 ? library : run.lean('MetaFacts', {keep: true, asPackage: true, timeoutMs: 900000});
        }).then(function (built) {
            if (built.code !== 0) {
                return {results: [], error: 'The META tables did not build: ' + leanLines(built.stdout + '\n' + built.stderr).slice(-3).join(' '),
                    facts: modules.facts, source: '', log: built.stdout + built.stderr};
            }
            return run.lean('MetaEval', {timeoutMs: 600000}).then(function (evaluated) {
                theorems = leanCheck.metaTheoremModule(program, leanCheck.readMetaEval(program, evaluated.stdout));
                run.write('Meta', theorems.source);
                return run.lean('Meta', {args: ['-DmaxErrors=0'], timeoutMs: 900000});
            }).then(function (lean) {
                var log = (lean.stderr || '') + '\n' + (lean.stdout || '');
                return {results: leanCheck.metaResults(program, theorems, log, nodesById), facts: modules.facts,
                    source: theorems.source, log: log, error: ''};
            });
        });
    }

    /**
     * What a result depends on: the three generated modules, the library files they rest on and the
     * Lean version. The same key
     * means the same proof, whatever commit it was generated from.
     */
    function inputKey(program, leanDir) {
        var inputs = {
            domain: sha256(program.domainModule),
            constraints: sha256(program.constraintsModule),
            model: sha256(program.modelModule),
            library: sha256((program.library || []).map(function (file) {
                return fs.readFileSync(path.join(leanDir, file), 'utf8');
            }).join('\n')),
            toolchain: fs.readFileSync(path.join(leanDir, 'lean-toolchain'), 'utf8').trim()
        };
        return {
            hash: sha256([inputs.domain, inputs.constraints, inputs.model, inputs.library,
                inputs.toolchain].join('\n')),
            inputs: inputs
        };
    }

    function reuseNote(lean) {
        if (lean.domainRebuilt) {
            return 'Domain.lean and Constraints.lean were rebuilt; Check.lean was checked against them.';
        }
        if (lean.constraintsRebuilt) {
            return 'Domain.olean was reused; Constraints.lean was rebuilt; Check.lean was checked against it.';
        }
        return 'Domain.olean and Constraints.olean were reused; only Check.lean was elaborated.';
    }

    function leanLines(output) {
        return String(output || '').split(/\r?\n/).map(function (line) {
            return line.trim();
        }).filter(Boolean);
    }

    function llmSettings(gmeConfig) {
        var component = gmeConfig && gmeConfig.rest && gmeConfig.rest.components &&
            gmeConfig.rest.components.leanllm;
        var llm = (component && component.options && component.options.llm) || {};
        var baseUrl = String(process.env.LLM_BASE_URL || llm.baseUrl || '').trim();
        var model = String(process.env.LLM_MODEL || llm.model || '').trim();
        var apiKey = String(process.env.LLM_API_KEY || llm.apiKey || '').trim();
        return {
            configured: baseUrl !== '' && model !== '',
            baseUrl: baseUrl,
            model: model,
            apiKey: apiKey
        };
    }

    function modelSketch(nodes, rootId) {
        var byId = {};
        var lines = [];
        (nodes || []).forEach(function (node) {
            byId[node.id] = node;
        });
        (nodes || []).slice(0, 40).forEach(function (node) {
            var children = (node.children || []).map(function (id) {
                var child = byId[id];
                return child && child.name ? child.name : id;
            });
            lines.push((node.id === rootId ? 'model ' : '') +
                (node.name || node.metaType || node.id) + ' : ' + (node.metaType || '') +
                (children.length ? ' children ' + children.join(', ') : ''));
        });
        if ((nodes || []).length > 40) {
            lines.push('... ' + ((nodes || []).length - 40) + ' more nodes');
        }
        return lines.join('\n');
    }

    function resultText(diagnosis) {
        if (!diagnosis.ok) {
            return (diagnosis.failures || []).map(function (failure) {
                return failure.detail;
            }).join('\n');
        }
        return 'All checks passed.';
    }

    function summarizeResult(settings, diagnosis, verdicts, text, nodes, rootId) {
        var headers;
        var controller;
        var timer;
        var prompt;
        if (!settings || !settings.configured) {
            return Promise.resolve('');
        }
        prompt = [
            'Model:',
            modelSketch(nodes, rootId),
            '',
            'Constraints:',
            text || '',
            '',
            'Result, rule by rule:'
        ].concat(verdicts.map(function (item) {
            return item.name + ': ' + item.label + '. ' + item.detail;
        }), '', 'Messages:', resultText(diagnosis));
        headers = {'Content-Type': 'application/json'};
        if (settings.apiKey) {
            headers.Authorization = 'Bearer ' + settings.apiKey;
        }
        controller = new AbortController();
        timer = setTimeout(function () { controller.abort(); }, 45000);
        return Promise.resolve().then(function () {
            return fetch(settings.baseUrl.replace(/\/$/, '') + '/chat/completions', {
            method: 'POST',
            headers: headers,
            body: JSON.stringify({
                model: settings.model,
                temperature: 0,
                messages: [
                    {
                        role: 'system',
                        content: 'You explain a model check to the person who built the model. ' +
                            'Use plain sentences. Name the constraints that failed and say why. ' +
                            'Report only the failures in the result. Do not invent extra problems. ' +
                            'Do not mention Lean, theorems, or source code. At most four sentences.'
                    },
                    {role: 'user', content: prompt.join('\n')}
                ]
            }),
            signal: controller.signal
            });
        }).then(function (response) {
            return response.text().then(function (body) {
                var json;
                var content;
                if (!response.ok) {
                    throw new Error('The summary request failed (' + response.status + ').');
                }
                json = JSON.parse(body);
                content = json.choices && json.choices[0] && json.choices[0].message &&
                    json.choices[0].message.content;
                if (!content) {
                    throw new Error('The summary response was empty.');
                }
                return String(content).trim();
            });
        }).catch(function () {
            return null;
        }).finally(function () {
            clearTimeout(timer);
        });
    }

    function leanLog(info) {
        var lines = [
            'exit: ' + (info.code === undefined || info.code === null ? 'not run' : info.code)
        ];
        if (info.command) {
            lines.push('command: ' + info.command);
        }
        if (info.cwd) {
            lines.push('cwd: ' + info.cwd);
        }
        if (info.note) {
            lines.push(info.note);
        }
        lines.push('');
        lines.push('--- stdout ---');
        lines.push(info.stdout || '');
        lines.push('--- stderr ---');
        lines.push(info.stderr || '');
        return lines.join('\n');
    }

    // The message that names a run record left for the evidence store (leanRun.keepRecord).
    var RECORD_MESSAGE = 'Run record for the evidence store: ';

    function saveRunRecord(plugin, files) {
        var artifact = plugin.blobClient.createArtifact('lean-check');
        return artifact.addFiles(files).then(function () {
            return artifact.save();
        }).then(function (hash) {
            plugin.result.addArtifact(hash);
            plugin.logger.info('Saved Lean run record ' + hash);
            return hash;
        });
    }

    /**
     * The end of a run's folder. When Lean failed (a command ended without an answer, or the plugin stopped with an
     * error), the user is told, and what the run wrote for Lean and the log of every command are kept: as a second
     * artifact, lean-error-log, when the server keeps run records in WebGME's blob storage (keepRunRecords), else in
     * the folder itself, which then stays on the server and is removed a day later. If the artifact cannot be saved
     * the folder stays as well, and the message says where.
     */
    function closeRun(plugin, run, error) {
        var files;
        var artifact;
        if (!run) {
            return Promise.resolve();
        }
        if (!error && !run.failed()) {
            run.end();
            return Promise.resolve();
        }
        if (!leanRun.settings(plugin.gmeConfig).keepRunRecords) {
            // Nothing goes into WebGME's blob storage. The run's folder stays on the server for a day, for whoever
            // looks after it; the user is told that Lean did not finish.
            plugin.createMessage(plugin.activeNode, 'Lean did not finish every step. What it was given and the log of ' +
                'each command stay on the server for a day, in ' + run.dir + '.', 'warning');
            return Promise.resolve();
        }
        try {
            files = run.files();
            if (error) {
                files['error.txt'] = String(error.stack || error.message || error);
            }
            artifact = plugin.blobClient.createArtifact('lean-error-log');
        } catch (readErr) {
            run.end();
            return Promise.resolve();
        }
        return artifact.addFiles(files).then(function () {
            return artifact.save();
        }).then(function (hash) {
            plugin.result.addArtifact(hash);
            plugin.createMessage(plugin.activeNode, 'Lean did not finish every step. What it was given and the log of ' +
                'each command are in lean-error-log.zip.', 'warning');
            run.end();
        }, function (saveErr) {
            plugin.logger.error('Could not save the Lean error log:', saveErr);
            plugin.createMessage(plugin.activeNode, 'Lean did not finish every step. Its files could not be saved as an ' +
                'artifact; they are on the server in ' + run.dir + ' for a day.', 'warning');
        });
    }

    /**
     * Move to the commit named in the configuration. WebGME's REST call for running a plugin takes
     * a commitHash but runs on the head of the branch (webgme-engine 2.32, managerbase.js
     * loadContext reads context.commitHash where the REST route sets context.commit).
     */
    CheckWithLean.prototype._loadCommit = function (commitHash, callback) {
        var self = this;
        var nodePath = self.activeNode ? self.core.getPath(self.activeNode) : '';
        self.project.loadObject(commitHash, function (err, commit) {
            if (err) {
                callback(err);
                return;
            }
            self.core.loadRoot(commit.root, function (rootErr, rootNode) {
                if (rootErr) {
                    callback(rootErr);
                    return;
                }
                self.core.loadByPath(rootNode, nodePath, function (nodeErr, node) {
                    self.commitHash = commitHash;
                    self.rootNode = rootNode;
                    self.activeNode = node;
                    callback(nodeErr);
                });
            });
        });
    };

    CheckWithLean.prototype.main = function (callback) {
        var self = this;
        var commitHash = self.getCurrentConfig().commitHash;
        // The project's kind picks the folder of theories for its language (theories.forText). Without one, the common folder.
        function withKind(next) {
            var asked;
            try {
                asked = self.project && typeof self.project.getProjectInfo === 'function' && self.project.getProjectInfo();
            } catch (err) {
                asked = null;
            }
            if (!asked || typeof asked.then !== 'function') {
                next();
                return;
            }
            asked.then(function (info) {
                self.projectKind = info && info.info && info.info.kind || '';
            }, function () {
                self.projectKind = '';
            }).then(function () {
                // Out of the promise, so that an error in the check is not taken for a rejection.
                setTimeout(next, 0);
            });
        }
        withKind(function () {
            if (!commitHash || commitHash === self.commitHash) {
                self._check(callback);
                return;
            }
            self._loadCommit(commitHash, function (err) {
                if (err) {
                    callback(err, self.result);
                    return;
                }
                self._check(callback);
            });
        });
    };

    /** The rule sets kept on the roots of the project's libraries, by the library's full name (docs/libraries.md). */
    function librarySets(core, rootNode) {
        return core.getLibraryNames(rootNode).sort().map(function (name) {
            var libraryRoot = core.getLibraryRoot(rootNode, name);
            return {library: name, text: libraryRoot ?
                constraintCheck.readStored(core.getRegistry(libraryRoot, 'constraints')).text : ''};
        }).filter(function (set) {
            return set.text && set.text.trim();
        });
    }

    /**
     * The theories named in the joined rule set. Those that a library's rules name are looked for first in the folder of
     * the library's name (theories/<library>/), then where any theory is; each gets the project's keys for its concepts,
     * or an error says that it does not fit the library (docs/libraries.md).
     */
    function libraryTheories(found, joined) {
        var result = Object.assign({}, found);
        (joined && joined.included || []).forEach(function (set) {
            if (!set.uses.length) {
                return;
            }
            var own = theories.forText(set.uses.map(function (name) { return 'uses ' + name; }).join('\n'),
                set.library.split('.').pop());
            set.uses.forEach(function (name) {
                var theory = own[name] || found[name];
                if (theory && !(result[name] && result[name].library)) {
                    result[name] = Object.assign(ruleSets.theoryFor(theory, set.library, joined.keys[set.library]),
                        {library: set.library});
                }
            });
        });
        return result;
    }

    /**
     * listTargets: the elements of the project, outside its libraries, that some rule set is written for (the project's
     * own or a library's), each with the sources of those sets. The evidence service checks each of them on every commit.
     * Reported as one message, 'Targets: ' followed by JSON [{node, name, type, sources}].
     */
    CheckWithLean.prototype._listTargets = function (callback) {
        var self = this;
        var core = self.core;
        var stored = constraintCheck.readStored(core.getRegistry(self.rootNode, 'constraints'));
        var language;
        var types;
        try {
            language = metaLanguage.buildLanguage(core, self.rootNode);
            types = ruleSets.targetTypes(stored.text, stored.scope, librarySets(core, self.rootNode), language.concepts);
        } catch (err) {
            callback(err, self.result);
            return;
        }
        core.loadSubTree(self.rootNode, function (err, nodes) {
            if (err) {
                callback(err, self.result);
                return;
            }
            var targets = [];
            var nameCount = {};
            nodes.forEach(function (node) {
                var key = core.getParent(node) ? core.getPath(core.getParent(node)) + '\n' + core.getAttribute(node, 'name') : '';
                nameCount[key] = (nameCount[key] || 0) + 1;
            });
            // A name that siblings share gets the start of the GUID: "Goal (a22708f8)".
            function placeLabel(at) {
                var name = core.getAttribute(at, 'name') || '(unnamed ' + core.getAttribute(core.getMetaType(at) || at, 'name') + ')';
                var key = core.getPath(core.getParent(at)) + '\n' + core.getAttribute(at, 'name');
                return nameCount[key] > 1 ? name + ' (' + core.getGuid(at).slice(0, 8) + ')' : name;
            }
            nodes.forEach(function (node) {
                var meta = core.getMetaType(node);
                var concept = meta && language.concepts[core.getPath(meta)];
                if (!concept || !types[concept.key] || core.isMetaNode(node) || core.isLibraryElement(node) ||
                    core.isLibraryRoot(node)) {
                    return;
                }
                // Where it sits in the project by the names a user sees; the paths are for links only.
                var names = [];
                for (var at = node; at && core.getParent(at); at = core.getParent(at)) {
                    names.unshift(placeLabel(at));
                }
                targets.push({node: core.getPath(node), name: core.getAttribute(node, 'name') || '', type: concept.key,
                    sources: types[concept.key], guid: core.getGuid(node), place: names.join(' / '),
                    parent: core.getPath(core.getParent(node))});
            });
            targets.sort(function (a, b) { return a.node < b.node ? -1 : a.node > b.node ? 1 : 0; });
            self.createMessage(self.rootNode, 'Targets: ' + JSON.stringify(targets), 'info');
            self.result.setSuccess(true);
            callback(null, self.result);
        });
    };

    CheckWithLean.prototype._check = function (callback) {
        var self = this;
        var config = self.getCurrentConfig();
        if (config.listTargets) {
            self._listTargets(callback);
            return;
        }
        var stored = constraintCheck.readStored(self.core.getRegistry(self.rootNode, 'constraints'));
        var scope = config.scope || stored.scope || constraintCheck.DEFAULT_SCOPE;
        var text = constraintCheck.ensureHeader(config.text || stored.text, scope);
        var leanDir = leanDirectory();

        if (!self.activeNode) {
            callback(new Error('Choose a model to check with Lean.'), self.result);
            return;
        }

        self.core.loadSubTree(self.activeNode, function (err, subtree) {
            var metaIds = {};
            var described = [];
            var metaFacts = {};
            var modelType;
            var language;
            var dsl;
            var program;
            var buildOptions;
            var rootPath;
            var rootRecord;
            var joined;

            var keys = {};

            if (err) {
                callback(err, self.result);
                return;
            }
            try {
                language = metaLanguage.buildLanguage(self.core, self.rootNode);
            } catch (languageErr) {
                callback(languageErr, self.result);
                return;
            }
            Object.keys(language.concepts).forEach(function (metaPath) {
                keys[metaPath] = language.concepts[metaPath].key;
            });
            subtree.forEach(function (node) {
                if (self.core.isMetaNode(node)) {
                    metaIds[self.core.getPath(node)] = true;
                }
            });
            subtree.forEach(function (node) {
                var record;
                if (metaIds[self.core.getPath(node)]) {
                    return;
                }
                record = describeNode(self.core, node, keys);
                record.children = record.children.filter(function (id) {
                    return !metaIds[id];
                });
                described.push(record);
                metaFacts[record.id] = metaLanguage.nodeMetaFacts(self.core, node);
            });
            rootPath = self.core.getPath(self.activeNode);
            rootRecord = null;
            described.forEach(function (record) {
                if (record.id === rootPath) {
                    rootRecord = record;
                }
            });
            modelType = rootRecord && rootRecord.metaType;
            if (!modelType || modelType === 'FCO') {
                callback(new Error('Choose a model to check: an element that is an instance of a concept. The root of a project usually is not.'), self.result);
                return;
            }
            // The rule sets of the libraries whose scope is this model join the project's own (docs/libraries.md).
            try {
                joined = ruleSets.join(text, config.libraryRules === false ? [] : librarySets(self.core, self.rootNode),
                    language.concepts, modelType);
            } catch (joinErr) {
                callback(joinErr, self.result);
                return;
            }
            if (!joined.own && !joined.included.length) {
                callback(new Error('Choose a direct instance of ' + [scope].concat(joined.skipped.map(function (set) {
                    return set.scope;
                })).filter(function (name, index, list) {
                    return name !== constraintCheck.DEFAULT_SCOPE && list.indexOf(name) === index;
                }).join(' or ') + '.'), self.result);
                return;
            }
            text = joined.text;
            if (!fs.existsSync(path.join(leanDir, 'lean-toolchain'))) {
                callback(new Error('No Lean project found: neither ./lean nor ./node_modules/webgme-lean/lean has a lean-toolchain.'), self.result);
                return;
            }

            // The GUIDs of the nodes, and of the nodes outside the checked part that it names; the structure check.
            structureOf(self.core, self.rootNode, subtree, described).then(function (structure) {
                proceed(structure);
            }, function (structureErr) {
                callback(structureErr, self.result);
            });

            function proceed(structure) {
                var structureProgram;
                var structureRun = null;
                // The folder of this run, from the first Lean command on (leanRun.startRun).
                var run = null;
                var library;
                try {
                    dsl = leanFix.generateDomainDSL({
                        name: projectName(self),
                        rootType: modelType,
                        nodes: leanCheck.metamodelNodes(language)
                    });
                    buildOptions = {
                        domainSource: leanFix.generateLeanTypes(dsl),
                        scopeType: modelType,
                        rootId: rootPath,
                        nodes: described,
                        guids: structure.guids,
                        text: text,
                        theories: libraryTheories(theories.forText(text, self.projectKind), joined),
                        constraintsOnly: !!config.constraintsOnly,
                        types: indexTypes(dsl.typeDefinitions),
                        // The META as WebGME's META check reads it (lean/WebGMELean/Metamodel.lean).
                        meta: {concepts: metaLanguage.readMetaRules(self.core, self.rootNode), facts: metaFacts,
                            typeOf: structure.typeOf, names: structure.names}
                    };
                    // Copies of what was read from the project, kept from the generator, to compare its files with.
                    var held = Object.assign({}, buildOptions, {text: text, nodes: JSON.parse(JSON.stringify(described)),
                        guids: Object.assign({}, structure.guids)});
                    program = leanCheck.buildProgram(buildOptions);
                    var differs = program.ok === false ? null : leanCheck.givenDiffers(program, held);
                    if (differs) {
                        throw new Error(differs + ' No verdict is given. This is an error of webgme-lean; please report it.');
                    }
                    structureProgram = projectStructure.program(structure.entries);
                    program.keepCompiled = config.byMeaning !== false;
                } catch (buildErr) {
                    callback(buildErr, self.result);
                    return;
                }
                var meaningSource = '';
                var meaningLog = '';
                var metaFactsSource = '';
                var metaSource = '';
                var metaLog = '';
                var nodesById = {};
                described.forEach(function (record) {
                    nodesById[record.id] = record;
                });
                function runFiles(verdict) {
                    var files = {
                        'constraints.txt': text,
                        'model.json': JSON.stringify(described, null, 2)
                    };
                    if (program && program.domainModule) {
                        files['Domain.lean'] = program.domainModule;
                    }
                    if (program && program.constraintsModule) {
                        files['Constraints.lean'] = program.constraintsModule;
                    }
                    if (program && program.modelModule) {
                        files['Check.lean'] = program.modelModule;
                    }
                    if (verdict) {
                        files['Verdict.lean'] = verdict.source;
                    }
                    if (meaningSource) {
                        files['Meaning.lean'] = meaningSource;
                        files['meaning.log'] = meaningLog;
                    }
                    if (metaSource) {
                        files['MetaFacts.lean'] = metaFactsSource;
                        files['Meta.lean'] = metaSource;
                        files['meta.log'] = metaLog;
                    }
                    if (structureProgram) {
                        // The table and its claims, and the library file that proves the procedures right.
                        files['ProjectStructure.lean'] = structureProgram.source;
                        files['Structure.lean'] = fs.readFileSync(path.join(leanDir, 'WebGMELean/Structure.lean'), 'utf8');
                    }
                    if (program && program.generalModule) {
                        files['General.lean'] = program.generalModule;
                    }
                    if (program && program.agreeModule) {
                        files['Agree.lean'] = program.agreeModule;
                    }
                    (program && program.library || []).forEach(function (file) {
                        files[path.basename(file)] = fs.readFileSync(path.join(leanDir, file), 'utf8');
                    });
                    if (program && program.source) {
                        files['model.lean'] = program.source;
                    }
                    return files;
                }

                // What the editor shows for each rule (verdicts.js), also when there is no evidence to keep.
                function resultsOf(evidence, invalid, error, summary) {
                    var results = {
                        nodeName: rootRecord.name, scope: modelType, summary: summary || '', error: error || '',
                        constraints: evidence && !Object.keys(invalid).length ? verdicts.ofEvidence(evidence) :
                            verdicts.ofInvalid(leanCheck.constraintSections(text), invalid),
                        // broken: what the editor shows; at: the same, each with the element it is about.
                        metamodel: {checked: 0, broken: [], at: []}, generator: [],
                        // GUIDs, containers and bases, checked before any rule (projectStructure).
                        structure: structureRun ? structureRun.results : []
                    };
                    (evidence && evidence.theorems || []).forEach(function (theorem) {
                        if (theorem.kind === 'meta') {
                            results.metamodel.checked += 1;
                            if (theorem.status === 'failed') {
                                results.metamodel.broken.push(theorem.statement);
                                results.metamodel.at.push({node: theorem.node, statement: theorem.statement});
                            }
                        } else if (theorem.kind === 'generator' && theorem.status === 'failed') {
                            results.generator.push(theorem.name);
                        }
                    });
                    return results;
                }

                function publish(logText, report, evidence, results, verdict) {
                    var files = runFiles(verdict);
                    files['results.json'] = JSON.stringify(results, null, 2);
                    if (evidence) {
                        evidence.recheck = recheck.FOLDER + '/recheck.sh';
                        files['evidence.json'] = JSON.stringify(evidence, null, 2);
                    }
                    files['lean.log'] = logText;
                    if (evidence) {
                        // The Lean project as it ran, the claimed theorems and a script: docs/rechecking.md.
                        Object.assign(files, recheck.files({
                            leanDir: leanDir, evidence: evidence,
                            namespaces: [program && program.namespace, structureProgram && 'ProjectStructure'],
                            modules: {
                                Domain: program && program.domainModule, Constraints: program && program.constraintsModule,
                                Structure: structureProgram && structureProgram.source, Check: program && program.modelModule,
                                Verdict: verdict && verdict.source, General: program && program.generalModule,
                                Agree: program && program.agreeModule, Meaning: meaningSource, MetaFacts: metaFactsSource, Meta: metaSource
                            }
                        }));
                    }
                    if (config.resultsMessage) {
                        self.createMessage(self.activeNode, verdicts.resultsMessage(results), 'debug');
                    }
                    if (config.recordFolder) {
                        // For the evidence store, which keeps it in its own database (src/evidence).
                        try {
                            self.createMessage(self.activeNode, RECORD_MESSAGE + leanRun.keepRecord(leanDir, files), 'info');
                        } catch (keepErr) {
                            self.createMessage(self.activeNode, 'The run record could not be left for the evidence store: ' +
                                (keepErr.message || keepErr), 'error');
                        }
                    }
                    // In WebGME's blob storage only if the server says so: it keeps every file it is given.
                    (leanRun.settings(self.gmeConfig).keepRunRecords ? saveRunRecord(self, files) : Promise.resolve())
                    .catch(function (saveErr) {
                        self.logger.error('Could not save the Lean run record:', saveErr);
                        self.createMessage(
                            self.activeNode,
                            'The run record could not be saved: ' + (saveErr.message || saveErr),
                            'warning'
                        );
                    }).then(function () {
                        // After the run record, so that the record stays the first artifact.
                        return closeRun(self, run);
                    }).then(function () {
                        report();
                        self.result.setSuccess(true);
                        callback(null, self.result);
                    });
                }

                if (config.generateOnly) {
                    self.createMessage(self.activeNode,
                        program.ok ? 'Input hash: ' + inputKey(program, leanDir).hash : program.error,
                        program.ok ? 'info' : 'error');
                    self.result.setSuccess(true);
                    callback(null, self.result);
                    return;
                }

                function reportInvalid(invalid, error) {
                    var names = Object.keys(invalid);
                    names.forEach(function (name) {
                        self.createMessage(self.activeNode, name + ' is not a valid rule: ' + invalid[name], 'error');
                    });
                    if (!names.length) {
                        self.createMessage(self.activeNode, error, 'error');
                    }
                }

                if (!program.ok) {
                    var invalid = leanCheck.invalidRules(buildOptions, program);
                    publish(leanLog({note: program.error}), function () {
                        reportInvalid(invalid, program.error);
                    }, null, resultsOf(null, invalid, Object.keys(invalid).length ? '' : program.error));
                    return;
                }

                var startedAt = new Date();

                function outputOf(lean) {
                    return (lean.stderr || '') + '\n' + (lean.stdout || '');
                }

                function theoremsOf(lean) {
                    return leanCheck.theoremResults({
                        source: program.modelModule,
                        log: outputOf(lean),
                        text: text,
                        always: program.always,
                        nodes: described,
                        rootId: rootPath,
                        exitCode: lean.code,
                        // A null code means Lean was stopped by the time limit.
                        finished: lean.modelChecked && (lean.code === 0 || lean.code === 1)
                    });
                }

                function evidenceOf(lean) {
                    var key = inputKey(program, leanDir);
                    var results = lean.results;
                    return {
                        format: 1,
                        projectId: self.projectId,
                        commitHash: self.commitHash,
                        rootHash: self.core.getHash(self.rootNode),
                        // With constraintsOnly, fewer nodes are checked than the scope holds, and no META rules.
                        constraintsOnly: !!config.constraintsOnly,
                        nodesInScope: described.length,
                        nodesChecked: program.nodeCount,
                        nodePath: rootPath,
                        nodeName: rootRecord.name,
                        scope: modelType,
                        constraintSet: (/^\s*constraintset\s+(\S+)/m.exec(text) || [])[1] || '',
                        // The rule sets of libraries in the check, with the names their rules have (docs/libraries.md).
                        librarySets: joined.included.map(function (set) {
                            return {library: set.library, rules: set.rules, uses: set.uses};
                        }),
                        inputHash: key.hash,
                        inputs: key.inputs,
                        status: results.status,
                        error: results.error,
                        theorems: results.theorems,
                        general: lean.general,
                        // Per rule: is its generated Lean proved to say what the rule means (research/translation-check)?
                        translation: lean.translation || [],
                        // Per rule: is its verdict derived from what the rule means, in the model as WebGME reports it?
                        meaning: lean.meaning || [],
                        // The model read a second time from WebGME's export, without its core, and found the same; null when
                        // not asked for (option compareReading).
                        reading: reading,
                        // GUIDs, containers and bases of the nodes the check relies on, checked before any rule.
                        structure: structureRun.results,
                        structureNodes: structureProgram.nodeCount,
                        // The time of the Lean run that checked it, also when its answer was kept from an earlier run.
                        structureSeconds: structureRun.seconds,
                        meaningSeconds: lean.meaningAt ? (lean.meaningAt - lean.provedAt) / 1000 : 0,
                        // The META check (lean/WebGMELean/Metamodel.lean); its verdicts are among the theorems, kind 'meta'.
                        metaSeconds: lean.metaAt ? (lean.metaAt - lean.meaningAt) / 1000 : 0,
                        startedAt: startedAt.toISOString(),
                        seconds: (lean.checkedAt - startedAt.getTime()) / 1000,
                        // Broken rules only: how long the proofs that they are broken took, and what is missing.
                        proofSeconds: lean.verdict ? (lean.provedAt - lean.checkedAt) / 1000 : 0,
                        proofError: lean.verdict ? lean.verdict.error : ''
                    };
                }

                /*
                 * Task 4 of research/translation-check/plan.md: read the model a second time, from the project as WebGME
                 * exports it and without WebGME's core, which built `model.json`. If the two readings differ, no verdict is
                 * given: the check would be about a model that is not the one in WebGME.
                 */
                var reading = null;
                function compareReading() {
                    var began = Date.now();
                    if (!config.compareReading) {
                        return Promise.resolve(null);
                    }
                    return storageUtils.getProjectJson(self.project, {commitHash: self.commitHash}).then(function (exported) {
                        var exportedAt = Date.now();
                        var differences = rawProject.compare(described, rawProject.read(exported).describe(rootPath, keys), 20);
                        if (differences.length) {
                            throw new Error('The model was read twice, by WebGME and from its export, and the readings differ, ' +
                                'so no verdict is given. This is an error of webgme-lean or of WebGME; please report it. ' +
                                'First differences (model.json / export):\n' + differences.join('\n'));
                        }
                        return {nodes: described.length, exportSeconds: (exportedAt - began) / 1000,
                            seconds: (Date.now() - began) / 1000};
                    });
                }

                // No verdict for a project that is not in shape: the record keeps what Lean proved about it.
                function reportStructure() {
                    var lines = structureRun.results.filter(function (rule) {
                        return rule.verdict !== 'holds';
                    }).map(function (rule) {
                        return 'Project structure, ' + rule.name + ': ' + (rule.verdict === 'broken' ? 'broken (' + rule.theorem +
                            ')' : 'not proved') + '. ' + rule.statement + (rule.nodes.length ? ' At: ' + rule.nodes.slice(0, 10).map(function (nodePath) {
                            return nodePath || '/';
                        }).join(', ') + (rule.nodes.length > 10 ? ' and ' + (rule.nodes.length - 10) + ' more' : '') : '');
                    });
                    var error = 'The project is not in the shape that WebGME\'s core keeps it in, so no rule is checked.\n' +
                        lines.join('\n');
                    var results = resultsOf(null, {}, error);
                    results.constraints.forEach(function (rule) {
                        rule.detail = 'Not checked, because the project\'s structure is broken.';
                    });
                    publish(leanLog({note: 'Project structure', stdout: structureRun.log}), function () {
                        lines.forEach(function (line) {
                            self.createMessage(self.activeNode, line, 'error');
                        });
                    }, {format: 1, projectId: self.projectId, commitHash: self.commitHash, nodePath: rootPath, status: 'failed',
                        error: error, structure: structureRun.results, structureNodes: structureProgram.nodeCount, theorems: []}, results);
                }

                compareReading().then(function (compared) {
                    reading = compared;
                    run = leanRun.startRun(leanDir, leanRun.settings(self.gmeConfig));
                    library = libraryKey(leanDir);
                    return Promise.resolve().then(function () {
                        startedAt = new Date();
                        return runStructure(structureProgram, run, leanDir, library).then(function (checked) {
                            structureRun = checked;
                            // A project that is not in shape gets no verdict: every rule takes its shape for granted.
                            return checked.results.every(function (rule) { return rule.verdict === 'holds'; }) ?
                                runIncrementalCheck(program, run, leanDir, library) : {structureBroken: true};
                        }).then(function (lean) {
                            if (lean.structureBroken) {
                                return lean;
                            }
                            // Without built constraints there is nothing to state the theorems about.
                            return (lean.modelChecked ? runGeneral(program, run, leanDir, library) : Promise.resolve([])).then(function (general) {
                                lean.general = general;
                                return lean.modelChecked ? runAgree(program, run, leanDir, library) : [];
                            }).then(function (translation) {
                                Object.assign(lean, {translation: translation, results: theoremsOf(lean), checkedAt: Date.now()});
                                return runVerdict(program, lean.results, outputOf(lean), run);
                            }).then(function (verdict) {
                                Object.assign(lean, {verdict: verdict, provedAt: Date.now()});
                                return lean.modelChecked ? runMeaning(program, lean.results, verdict, run) : {results: [], source: ''};
                            }).then(function (meaning) {
                                meaningSource = meaning.source;
                                meaningLog = meaning.log || '';
                                Object.assign(lean, {meaning: meaning.results, meaningAt: Date.now()});
                                return lean.modelChecked ? runMetaCheck(program, run, nodesById) : null;
                            }).then(function (meta) {
                                metaFactsSource = meta ? meta.facts : '';
                                metaSource = meta ? meta.source : '';
                                metaLog = meta && meta.log || '';
                                // The META verdicts join the rule verdicts: a broken META rule fails the check.
                                if (meta) {
                                    lean.results.theorems = lean.results.theorems.concat(meta.results);
                                    if (meta.error) {
                                        lean.results.error = lean.results.error || meta.error;
                                        lean.results.status = 'error';
                                    } else if (lean.results.status === 'passed' && meta.results.some(function (item) {
                                        return item.status !== 'proved';
                                    })) {
                                        lean.results.status = 'failed';
                                    }
                                }
                                return Object.assign(lean, {meta: meta, metaAt: Date.now()});
                            });
                        });
                    });
                }).then(function (lean) {
                    if (lean.structureBroken) {
                        reportStructure();
                        return;
                    }
                    var output = outputOf(lean);
                    var evidence = evidenceOf(lean);
                    var invalid = lean.modelChecked ? {} : leanCheck.invalidRules(buildOptions, program, output);
                    var names = Object.keys(invalid);
                    var diagnosis;
                    if (names.length) {
                        evidence.error = names.map(function (name) {
                            return name + ' is not a valid rule: ' + invalid[name];
                        }).join('\n');
                    }
                    // Diagnose against the model module: theorem lines and Lean errors live there.
                    diagnosis = leanCheck.diagnoseRun({
                        source: program.modelModule,
                        log: output,
                        text: text,
                        always: program.always,
                        nodes: described,
                        rootId: rootPath,
                        ok: lean.code === 0
                    });
                    function reportMessages() {
                        if (lean.code === 127) {
                            self.createMessage(
                                self.activeNode,
                                leanLines(output)[0] || 'Lean is not available. Install elan, then run lake update in the lean directory.',
                                'error'
                            );
                            return;
                        }
                        if (names.length) {
                            reportInvalid(invalid);
                            return;
                        }
                        // Only what Lean found. The words of the language model are in the results, marked as such.
                        if (lean.code === 0 && lean.results.status === 'passed') {
                            self.createMessage(self.activeNode, resultText(diagnosis), 'info');
                        } else {
                            (diagnosis.failures || []).forEach(function (failure) {
                                self.createMessage(self.activeNode, failure.detail, 'error');
                            });
                        }
                        lean.general.forEach(function (item) {
                            self.createMessage(self.activeNode, item.status === 'proved'
                                ? item.constraint + ', for every model: ' + item.meaning
                                : 'Lean did not accept ' + item.name + ', a theorem generated for every model. This is a ' +
                                    'generator error. The result for this model stands.',
                            item.status === 'proved' ? 'info' : 'warning');
                        });
                        (lean.results.theorems || []).filter(function (theorem) {
                            return theorem.kind === 'meta' && theorem.status !== 'proved';
                        }).forEach(function (theorem) {
                            self.createMessage(self.activeNode, (nodesById[theorem.node] && nodesById[theorem.node].name ||
                                theorem.node) + ' [' + theorem.node + ']: ' + theorem.statement,
                                theorem.status === 'failed' ? 'error' : 'warning');
                        });
                        self.logger.info('Lean exited ' + lean.code + ' (' +
                            (lean.domainRebuilt ? 'domain rebuilt' : lean.constraintsRebuilt
                                ? 'domain reused, constraints rebuilt' : 'domain and constraints reused') + ')');
                    }
                    // No words of the language model on rules with `always`: it was seen to invent causes for "Not shown".
                    var summaryPromise = lean.code === 0 || lean.code === 127 || names.length || (program.always || []).length
                        ? Promise.resolve('')
                        : summarizeResult(llmSettings(self.gmeConfig), diagnosis, resultsOf(evidence, invalid).constraints, text, described, rootPath);
                    return summaryPromise.then(function (summary) {
                        publish(leanLog({
                            code: lean.code,
                            command: lean.command,
                            cwd: run.dir + ' (the folder of this check, removed after it)',
                            note: reuseNote(lean),
                            stdout: lean.stdout,
                            stderr: lean.stderr
                        }), function () {
                            reportMessages();
                        }, evidence, resultsOf(evidence, invalid,
                            lean.code === 127 ? leanLines(output)[0] || 'Lean is not available.' : evidence.error, summary),
                            lean.verdict);
                    });
                }).catch(function (runErr) {
                    closeRun(self, run, runErr).then(function () {
                        callback(runErr, self.result);
                    });
                });
            }
        });
    };

    return CheckWithLean;
});
