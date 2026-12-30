/*globals define*/
/*eslint-env node, browser*/

/**
 * Generates Lean modules for a model instance and runs them with the
 * toolchain in the lean/ directory. Domain types and constraint defs are
 * written to Generated/Domain.lean and rebuilt only when that text changes,
 * so repeated checks of different instances reuse the compiled domain.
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
        runCommand = leanRun.runCommand,
        sha256 = leanRun.sha256,
        withLock = leanRun.withLock;

    // `lake build` for the library modules a generated module imports, besides those named: `lake env lean` does not
    // build them, and a fresh install has none built (Parse and Runs were missed this way).
    function buildFor(source, named) {
        var modules = (named || []).slice();
        (String(source || '').match(/^import WebGMELean\.\S+/gm) || []).forEach(function (line) {
            var name = line.slice('import '.length);
            if (modules.indexOf(name) === -1) {
                modules.push(name);
            }
        });
        return ['lake', 'build'].concat(modules);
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

    /**
     * The structure check, before any rule: GUIDs, containers and bases as WebGME's core claims to keep them
     * (projectStructure, WebGMELean.Structure). Lean runs again only when the table changed.
     */
    function runStructure(structure, leanDir) {
        var generatedDir = path.join(leanDir, 'Generated');
        var storedPath = path.join(generatedDir, 'structure.json');
        var sourcePath = path.join(generatedDir, 'Structure.lean');
        var key = sha256([structure.source, fs.readFileSync(path.join(leanDir, 'lean-toolchain'), 'utf8'),
            fs.readFileSync(path.join(leanDir, 'WebGMELean/Structure.lean'), 'utf8')].join('\n'));
        var stored = null;
        try {
            stored = JSON.parse(fs.readFileSync(storedPath, 'utf8'));
        } catch (err) {
            stored = null;
        }
        var began = Date.now();
        if (stored && stored.key === key) {
            return Promise.resolve({results: stored.results, log: stored.log, reused: true, seconds: stored.seconds || 0});
        }
        writeIfChanged(sourcePath, structure.source);
        return runCommand(['lake', 'build', 'WebGMELean.Structure'], leanDir).then(function () {
            return runCommand(['lake', 'env', 'lean', sourcePath], leanDir);
        }).then(function (lean) {
            var log = (lean.stderr || '') + '\n' + (lean.stdout || '');
            var results = projectStructure.results(structure, log);
            var seconds = (Date.now() - began) / 1000;
            if (lean.code === 0 || lean.code === 1) {
                fs.writeFileSync(storedPath, JSON.stringify({key: key, results: results, log: log, seconds: seconds}) + '\n');
            }
            return {results: results, log: log, reused: false, seconds: seconds};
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

    function writeIfChanged(filePath, contents) {
        var next = String(contents || '');
        var previous = null;
        try {
            previous = fs.readFileSync(filePath, 'utf8');
        } catch (err) {
            previous = null;
        }
        if (previous === next) {
            return false;
        }
        fs.mkdirSync(path.dirname(filePath), {recursive: true});
        fs.writeFileSync(filePath, next);
        return true;
    }

    /**
     * Write the three generated modules and check the model against them.
     *
     *   Generated/Domain.lean       types and META rules       (changes with the META)
     *   Generated/Constraints.lean  constraint defs            (changes with the constraint text)
     *   Generated/Check.lean        the model and its theorems (changes every run)
     *
     * Each module is rewritten only when its text changes, so Lake reuses Domain.olean while
     * constraints are edited, and both .olean files while only the model changes.
     */
    // Where `lean -o` puts a generated module, so that Meaning.lean can import it. Lean writes it only for a file
    // without errors.
    function compiledPath(leanDir, name) {
        return path.join(leanDir, '.lake', 'build', 'lib', 'lean', 'Generated', name + '.olean');
    }

    // `-o` arguments that keep the checked file as a module for runMeaning, after removing an older one.
    function keepCompiled(program, leanDir, name) {
        var target = compiledPath(leanDir, name);
        try {
            fs.unlinkSync(target);
        } catch (err) {
            // There was none.
        }
        return program.meaning && program.keepCompiled ? ['-o', target] : [];
    }

    function runIncrementalCheck(program, leanDir) {
        var generatedDir = path.join(leanDir, 'Generated');
        var domainPath = path.join(generatedDir, 'Domain.lean');
        var constraintsPath = path.join(generatedDir, 'Constraints.lean');
        var checkPath = path.join(generatedDir, 'Check.lean');
        var hashPath = path.join(generatedDir, 'modules.hash');
        var hashes = {
            // With the version of Lean: another version cannot read the compiled files.
            domain: sha256(program.domainModule + fs.readFileSync(path.join(leanDir, 'lean-toolchain'), 'utf8')),
            constraints: sha256(program.constraintsModule)
        };
        var stored = {};
        var domainChanged;
        var constraintsChanged;
        try {
            stored = JSON.parse(fs.readFileSync(hashPath, 'utf8'));
        } catch (err) {
            stored = {};
        }
        domainChanged = writeIfChanged(domainPath, program.domainModule) || stored.domain !== hashes.domain;
        constraintsChanged = writeIfChanged(constraintsPath, program.constraintsModule) ||
            stored.constraints !== hashes.constraints ||
            // Lake's build folder can be gone while the texts stay, as after deleting .lake: build again.
            !fs.existsSync(compiledPath(leanDir, 'Constraints'));
        writeIfChanged(checkPath, program.modelModule);

        function result(code, stdout, stderr, command) {
            return {
                code: code,
                stdout: stdout || '',
                stderr: stderr || '',
                command: command,
                domainRebuilt: domainChanged,
                constraintsRebuilt: domainChanged || constraintsChanged,
                checkPath: checkPath,
                domainPath: domainPath,
                constraintsPath: constraintsPath
            };
        }

        function checkModel(build) {
            var prefix = build ? 'lake build Generated.Constraints && ' : '';
            // All errors are wanted: each names a rule that is broken. Lean stops after 100 by default.
            return runCommand(['lake', 'env', 'lean', '-DmaxErrors=0'].concat(keepCompiled(program, leanDir, 'Check'), [checkPath]),
                leanDir).then(function (lean) {
                return Object.assign(result(lean.code,
                    ((build && build.stdout) || '') + (lean.stdout || ''),
                    ((build && build.stderr) || '') + (lean.stderr || ''),
                    prefix + 'lake env lean -DmaxErrors=0 ' + checkPath), {modelChecked: true});
            });
        }

        if (!domainChanged && !constraintsChanged) {
            return checkModel(null);
        }
        // Building Constraints builds Domain first, and Lake skips Domain when it is unchanged.
        return runCommand(['lake', 'build', 'Generated.Constraints'], leanDir).then(function (build) {
            if (build.code !== 0) {
                return result(build.code, build.stdout, build.stderr, 'lake build Generated.Constraints');
            }
            fs.writeFileSync(hashPath, JSON.stringify(hashes) + '\n');
            return checkModel(build);
        });
    }

    /**
     * Check the theorems that hold for every model. They depend on the constraints and the library, not
     * on the model, so Lean runs again only when one of those changed. They are no part of the verdict.
     */
    function runGeneral(program, leanDir) {
        var generatedDir = path.join(leanDir, 'Generated');
        var storedPath = path.join(generatedDir, 'general.json');
        var generalPath = path.join(generatedDir, 'General.lean');
        var key;
        var stored = null;
        if (!program.generalModule) {
            return Promise.resolve([]);
        }
        key = sha256([program.domainModule, program.constraintsModule, program.generalModule].concat(
            ['lean-toolchain', 'WebGMELean/Coverage.lean', 'WebGMELean/Argument.lean', 'WebGMELean/Always.lean', 'WebGMELean/Network.lean',
                'WebGMELean/Reach.lean', 'WebGMELean/Runs.lean'].map(function (file) {
                return fs.readFileSync(path.join(leanDir, file), 'utf8');
            })).join('\n'));
        try {
            stored = JSON.parse(fs.readFileSync(storedPath, 'utf8'));
        } catch (err) {
            stored = null;
        }
        if (stored && stored.key === key) {
            return Promise.resolve(stored.results);
        }
        writeIfChanged(generalPath, program.generalModule);
        return runCommand(buildFor(program.generalModule, ['WebGMELean.Coverage', 'WebGMELean.Argument', 'WebGMELean.Always',
            'WebGMELean.Network', 'WebGMELean.Reach']), leanDir).then(function () {
            return runCommand(['lake', 'env', 'lean', generalPath], leanDir);
        }).then(function (lean) {
            var results = leanCheck.generalResults(program, lean.stdout);
            // A time limit is not an answer to keep.
            if (lean.code === 0 || lean.code === 1) {
                fs.writeFileSync(storedPath, JSON.stringify({key: key, results: results}) + '\n');
            }
            return results;
        });
    }

    /**
     * The translation check: each rule's generated Lean says what the rule means (leanCheck.agreeResults). Like the
     * general theorems it names no model, so Lean runs again only when the constraints or the library changed.
     */
    function runAgree(program, leanDir) {
        var generatedDir = path.join(leanDir, 'Generated');
        var storedPath = path.join(generatedDir, 'agree.json');
        var agreePath = path.join(generatedDir, 'Agree.lean');
        var key;
        var stored = null;
        if (!program.agreeModule) {
            return Promise.resolve(leanCheck.agreeResults(program, ''));
        }
        key = sha256([program.domainModule, program.constraintsModule, program.agreeModule].concat(
            ['lean-toolchain', 'WebGMELean/Argument.lean', 'WebGMELean/Rules.lean', 'WebGMELean/RulesAgree.lean',
                'WebGMELean/Parse.lean', 'WebGMELean/Coverage.lean'].map(function (file) {
                return fs.readFileSync(path.join(leanDir, file), 'utf8');
            })).join('\n'));
        try {
            stored = JSON.parse(fs.readFileSync(storedPath, 'utf8'));
        } catch (err) {
            stored = null;
        }
        if (stored && stored.key === key) {
            return Promise.resolve(stored.results);
        }
        writeIfChanged(agreePath, program.agreeModule);
        return runCommand(buildFor(program.agreeModule, ['WebGMELean.RulesAgree']), leanDir).then(function () {
            return runCommand(['lake', 'env', 'lean', agreePath], leanDir);
        }).then(function (lean) {
            var results = leanCheck.agreeResults(program, lean.stdout);
            if (lean.code === 0 || lean.code === 1) {
                fs.writeFileSync(storedPath, JSON.stringify({key: key, results: results}) + '\n');
            }
            return results;
        });
    }

    /**
     * After a check that found something broken: the same model with every verdict as a theorem that Lean accepts
     * (leanCheck.verdictModule). It has a longer time limit of its own, and the verdicts stand whatever comes of it.
     */
    function runVerdict(program, results, output, leanDir) {
        var source = leanCheck.verdictModule(program, results, output);
        var verdictPath = path.join(leanDir, 'Generated', 'Verdict.lean');
        if (!source) {
            return Promise.resolve(null);
        }
        writeIfChanged(verdictPath, source);
        return runCommand(['lake', 'env', 'lean', '-DmaxErrors=0'].concat(keepCompiled(program, leanDir, 'Verdict'), [verdictPath]),
            leanDir, 300000).then(function (lean) {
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
     * else Verdict.lean, where every verdict is a theorem. Like the verdict proofs, it has a time limit of its own,
     * and the verdicts stand whatever comes of it.
     */
    function runMeaning(program, results, verdict, leanDir) {
        var verdicts = {};
        var importName = fs.existsSync(compiledPath(leanDir, 'Check')) ? 'Generated.Check' :
            verdict && fs.existsSync(compiledPath(leanDir, 'Verdict')) ? 'Generated.Verdict' : null;
        var module;
        var meaningPath = path.join(leanDir, 'Generated', 'Meaning.lean');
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
        writeIfChanged(meaningPath, module.source);
        return runCommand(buildFor(module.source, ['WebGMELean.RulesFacts']), leanDir).then(function () {
            return runCommand(['lake', 'env', 'lean', '-DmaxErrors=0', meaningPath], leanDir, 300000);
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
    function runMetaCheck(program, leanDir, nodesById) {
        var generated = path.join(leanDir, 'Generated');
        var modules;
        var theorems;
        if (!program.meta) {
            return Promise.resolve(null);
        }
        modules = leanCheck.metaModules(program);
        writeIfChanged(path.join(generated, 'MetaFacts.lean'), modules.facts);
        writeIfChanged(path.join(generated, 'MetaEval.lean'), modules.eval);
        return runCommand(['lake', 'build', 'WebGMELean.Metamodel', 'Generated.MetaFacts'], leanDir, 900000).then(function (built) {
            if (built.code !== 0) {
                return {results: [], error: 'The META tables did not build: ' + leanLines(built.stdout + '\n' + built.stderr).slice(-3).join(' '),
                    facts: modules.facts, source: '', log: built.stdout + built.stderr};
            }
            return runCommand(['lake', 'env', 'lean', path.join(generated, 'MetaEval.lean')], leanDir, 600000).then(function (evaluated) {
                theorems = leanCheck.metaTheoremModule(program, leanCheck.readMetaEval(program, evaluated.stdout));
                writeIfChanged(path.join(generated, 'Meta.lean'), theorems.source);
                return runCommand(['lake', 'env', 'lean', '-DmaxErrors=0', path.join(generated, 'Meta.lean')], leanDir, 900000);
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
                callback(new Error('No Lean project found. Set WEBGME_LEAN_DIR, or run lake update in lean/.'), self.result);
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
                    saveRunRecord(self, files).then(function () {
                        report();
                        self.result.setSuccess(true);
                        callback(null, self.result);
                    }).catch(function (saveErr) {
                        self.logger.error('Could not save the Lean run record:', saveErr);
                        self.createMessage(
                            self.activeNode,
                            'The run record could not be saved: ' + (saveErr.message || saveErr),
                            'warning'
                        );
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
                    return withLock(leanDir, function () {
                        startedAt = new Date();
                        return runStructure(structureProgram, leanDir).then(function (checked) {
                            structureRun = checked;
                            // A project that is not in shape gets no verdict: every rule takes its shape for granted.
                            return checked.results.every(function (rule) { return rule.verdict === 'holds'; }) ?
                                runIncrementalCheck(program, leanDir) : {structureBroken: true};
                        }).then(function (lean) {
                            if (lean.structureBroken) {
                                return lean;
                            }
                            // Without built constraints there is nothing to state the theorems about.
                            return (lean.modelChecked ? runGeneral(program, leanDir) : Promise.resolve([])).then(function (general) {
                                lean.general = general;
                                return lean.modelChecked ? runAgree(program, leanDir) : [];
                            }).then(function (translation) {
                                Object.assign(lean, {translation: translation, results: theoremsOf(lean), checkedAt: Date.now()});
                                return runVerdict(program, lean.results, outputOf(lean), leanDir);
                            }).then(function (verdict) {
                                Object.assign(lean, {verdict: verdict, provedAt: Date.now()});
                                return lean.modelChecked ? runMeaning(program, lean.results, verdict, leanDir) : {results: [], source: ''};
                            }).then(function (meaning) {
                                meaningSource = meaning.source;
                                meaningLog = meaning.log || '';
                                Object.assign(lean, {meaning: meaning.results, meaningAt: Date.now()});
                                return lean.modelChecked ? runMetaCheck(program, leanDir, nodesById) : null;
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
                            cwd: leanDir,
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
                    callback(runErr, self.result);
                });
            }
        });
    };

    return CheckWithLean;
});
