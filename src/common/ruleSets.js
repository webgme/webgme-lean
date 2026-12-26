/*globals define*/
/*eslint-env node, browser*/
/**
 * Rule sets that travel with libraries (docs/libraries.md). A library's root keeps its rule set in the registry
 * `constraints`, as a project's root does, and WebGME keeps that registry when the library is imported or updated.
 * The rules of a library name concepts as the library project names them; in a project that holds several libraries
 * a concept whose name is no longer unique has a longer key (docs/naming.md). This module gives each library's rules
 * the project's keys, puts the library's name in front of its rule and definition names, and joins the sets whose
 * scope is the checked model into one rule set. Nothing in what a rule means changes: the joined text is checked like
 * any other.
 */
(function (factory) {
    if (typeof define === 'function' && define.amd) {
        define(['webgme-lean/constraintCheck', 'webgme-lean/leanFix'], factory);
    } else if (typeof module === 'object' && module.exports) {
        module.exports = factory(require('./constraintCheck'), require('./leanFix'));
    }
}(function (constraintCheck, leanFix) {
    'use strict';

    var MEMBER = {'.': true, '->': true, '[': true};
    var BINDERS = {forall: true, exists: true, one: true};

    /**
     * The keys a library project gives its concepts, each with the key this project gives the same concept. `concepts`
     * is metaLanguage's map of META nodes; `library` the library's full name, such as `ALC_EP_Meta.SEAM`.
     */
    function keysOf(concepts, library) {
        var prefix = library + '.';
        var members = [];
        var keys = {};
        Object.keys(concepts).forEach(function (metaPath) {
            var concept = concepts[metaPath];
            var full = concept.fullyQualifiedName || '';
            if (full.indexOf(prefix) === 0) {
                // In the library's own project its namespace is not part of the names.
                members.push({path: metaPath, name: concept.name, fullyQualifiedName: full.slice(prefix.length),
                    guid: concept.guid, key: concept.key});
            }
        });
        // The library project's keys, by the same function that gives this project its keys (docs/naming.md).
        var local = leanFix.conceptKeys(members);
        members.forEach(function (member) {
            keys[local.get(member.path)] = member.key;
        });
        return keys;
    }

    /** A short name for the rules of a library: its own name, or its full name when two libraries share the short one. */
    function prefixes(libraries) {
        var counts = {};
        var result = {};
        libraries.forEach(function (library) {
            var short = library.split('.').pop();
            counts[short] = (counts[short] || 0) + 1;
        });
        libraries.forEach(function (library) {
            var short = library.split('.').pop();
            result[library] = (counts[short] === 1 ? short : library).replace(/\W/g, '_');
        });
        return result;
    }

    function tokenEnd(text, token) {
        return token.at + (text.charAt(token.at) === '«' ? token.v.length + 2 : token.v.length);
    }

    /**
     * One library's rule set with the project's keys and the library's prefix. Returns the scope (a project key, or ''
     * when the set names none), the body without its header, the theories it uses and the names it gives its rules.
     */
    function translate(text, keys, prefix, library) {
        var tokens = constraintCheck.tokenize(text);
        var ownNames = {};
        var bound = {};
        var edits = [];
        var scope = '';
        var uses = [];
        var rules = [];
        var i;

        constraintCheck.parseText(text);   // A set that does not parse is reported as it stands.
        for (i = 0; i < tokens.length; i += 1) {
            var token = tokens[i];
            var next = tokens[i + 1];
            if ((token.k === 'define' || token.k === 'constraint') && next && next.k === 'ident') {
                ownNames[next.v] = true;
                if (token.k === 'constraint') {
                    rules.push({name: next.v, as: prefix + '__' + next.v});
                }
            }
            if (BINDERS[token.k] && next && next.k === 'ident') {
                bound[next.v] = true;
            }
            if (token.k === 'ident' && (token.v === 'all' || token.v === 'any') && next && next.k === '(' &&
                    tokens[i + 2] && tokens[i + 2].k === 'ident') {
                bound[tokens[i + 2].v] = true;
            }
        }
        for (i = 0; i < tokens.length; i += 1) {
            var current = tokens[i];
            var before = tokens[i - 1];
            if (current.k === 'constraintset') {
                // The header: the joined set has one, for the checked model.
                var scopeToken = tokens[i + 3];
                scope = Object.prototype.hasOwnProperty.call(keys, scopeToken.v) ? keys[scopeToken.v] : scopeToken.v;
                edits.push({from: current.at, to: tokenEnd(text, scopeToken), text: ''});
                i += 3;
                continue;
            }
            if (current.k !== 'ident' || before && MEMBER[before.k]) {
                continue;
            }
            if (current.v === 'uses' && tokens[i + 1] && tokens[i + 1].k === 'ident') {
                uses.push(tokens[i + 1].v);
                i += 1;
                continue;
            }
            if (ownNames[current.v]) {
                if (bound[current.v]) {
                    throw new Error('In the rules of the library ' + library + ', ' + current.v + ' names both a ' +
                        'variable and a rule or definition. Rename the variable.');
                }
                edits.push({from: current.at, to: tokenEnd(text, current), text: prefix + '__' + current.v});
            } else if (Object.prototype.hasOwnProperty.call(keys, current.v) && keys[current.v] !== current.v) {
                if (bound[current.v]) {
                    throw new Error('In the rules of the library ' + library + ', ' + current.v + ' names both a ' +
                        'variable and a concept whose name this project writes as ' + keys[current.v] + '. Rename the variable.');
                }
                edits.push({from: current.at, to: tokenEnd(text, current), text: leanFix.leanAtom(keys[current.v])});
            }
        }
        edits.sort(function (a, b) { return b.from - a.from; });
        edits.forEach(function (edit) {
            text = text.slice(0, edit.from) + edit.text + text.slice(edit.to);
        });
        return {scope: scope, body: text.replace(/^[ \t]*\r?\n/, ''), uses: uses, rules: rules};
    }

    /** A library's text may hold several rule sets, each from its `constraintset` line to the next. */
    function parts(text) {
        var starts = [];
        var pattern = /^[ \t]*constraintset\b/gm;
        var match;
        while ((match = pattern.exec(text)) !== null) {
            starts.push(match.index);
        }
        if (starts.length < 2) {
            return [text];
        }
        return starts.map(function (start, i) {
            // What comes before the first header belongs to the first set.
            return text.slice(i ? start : 0, starts[i + 1] === undefined ? text.length : starts[i + 1]);
        });
    }

    /**
     * The rule set to check on a model of concept `scopeType`: the project's own set, if it is for that concept, and
     * the sets of the libraries that are. `sets` lists `{library, text}`. Returns the joined text and, for each set,
     * whether it was included and the names its rules have in the joined text; `keys` maps each library's concept keys
     * to the project's, for its theories.
     */
    function join(own, sets, concepts, scopeType) {
        var ownScope = constraintCheck.scopeInText(own || '');
        var withRules = (sets || []).filter(function (set) { return set.text && set.text.trim(); });
        var shortNames = prefixes(withRules.map(function (set) { return set.library; }));
        var included = [];
        var skipped = [];
        var blocks = [];
        var keys = {};
        var ownIn = !!(own && own.trim()) && (!ownScope || ownScope === scopeType ||
            ownScope === constraintCheck.DEFAULT_SCOPE);

        withRules.forEach(function (whole) {
            var libraryKeys = keysOf(concepts, whole.library);
            parts(whole.text).forEach(function (text) {
                add({library: whole.library, text: text}, libraryKeys);
            });
        });

        function add(set, libraryKeys) {
            var translated = translate(set.text, libraryKeys, shortNames[set.library], set.library);
            var entry = {library: set.library, scope: translated.scope, prefix: shortNames[set.library],
                rules: translated.rules, uses: translated.uses};
            if (translated.scope && translated.scope !== scopeType && translated.scope !== constraintCheck.DEFAULT_SCOPE) {
                skipped.push(entry);
                return;
            }
            keys[set.library] = libraryKeys;
            included.push(entry);
            blocks.push('// The rules of the library ' + set.library + '.\n' + translated.body.replace(/\s*$/, '') + '\n');
        }
        if (!blocks.length) {
            return {text: own, own: ownIn, included: included, skipped: skipped, keys: keys};
        }
        var ownBody = ownIn ? constraintCheck.ensureHeader(own, scopeType) : constraintCheck.ensureHeader('', scopeType);
        return {
            text: ownBody.replace(/\s*$/, '') + '\n\n' + blocks.join('\n'),
            own: ownIn,
            included: included,
            skipped: skipped,
            keys: keys
        };
    }

    /**
     * A theory named by a library's rules, with the concepts it names given the project's keys. A concept the library
     * does not have means the theory does not fit the library: an error that names both, before Lean is run.
     */
    function theoryFor(theory, library, keys) {
        function key(name, what) {
            if (!name) {
                return name;
            }
            if (!Object.prototype.hasOwnProperty.call(keys, name)) {
                throw new Error('The theory ' + theory.name + ' does not fit the library ' + library + ': it names the ' +
                    what + ' ' + name + ', which the library does not have.');
            }
            return keys[name];
        }
        var copy = JSON.parse(JSON.stringify(theory));
        copy.scope = key(theory.scope, 'concept');
        copy.reads = (theory.reads || []).map(function (name) { return key(name, 'concept'); });
        if (copy.runs) {
            copy.runs.start = key(copy.runs.start, 'start concept');
            copy.runs.step = key(copy.runs.step, 'step concept');
            if (copy.runs.state && copy.runs.state.of) {
                copy.runs.state.of = key(copy.runs.state.of, 'state concept');
            }
        }
        return copy;
    }

    /** The name of the project's own rule set and of the metamodel among the sources of a result. */
    var PROJECT = 'Project';
    var METAMODEL = 'Metamodel';

    /**
     * Which concepts a rule set is written for, and by which sources: {concept key: ['Project', library, ...]}. The
     * project's own set counts with the scope in its header (or `scope`); a library's sets with theirs, in the project's
     * keys. Sets for ROOT, or without a scope, apply wherever a check runs and name no concept here.
     */
    function targetTypes(own, scope, sets, concepts) {
        var result = {};
        function add(type, source) {
            if (!type || type === constraintCheck.DEFAULT_SCOPE) {
                return;
            }
            result[type] = result[type] || [];
            if (result[type].indexOf(source) === -1) {
                result[type].push(source);
            }
        }
        if (own && own.trim()) {
            add(constraintCheck.scopeInText(own) || scope, PROJECT);
        }
        (sets || []).filter(function (set) { return set.text && set.text.trim(); }).forEach(function (set) {
            var libraryKeys = keysOf(concepts, set.library);
            parts(set.text).forEach(function (text) {
                var header = /^\s*constraintset\s+\S+\s+for\s+(«[^»\n]*»|\S+)/m.exec(text);
                var local = header ? header[1].replace(/^«|»$/g, '') : '';
                add(Object.prototype.hasOwnProperty.call(libraryKeys, local) ? libraryKeys[local] : local, set.library);
            });
        });
        return result;
    }

    /**
     * A check's result split by where the rules came from: {source: {status, broken, rules}}. status is passed, failed or
     * error (some rule has no verdict); broken counts the elements that break the source's rules. The project's own rules
     * are those no library brought; META rules are the metamodel's. Generator self-checks belong to no source: one that
     * fails leaves every source without a verdict.
     */
    function bySource(evidence) {
        var owner = {};
        var result = {};
        var generatorFailed = (evidence.theorems || []).some(function (theorem) {
            return theorem.kind === 'generator' && theorem.status !== 'proved';
        });
        (evidence.librarySets || []).forEach(function (set) {
            set.rules.forEach(function (rule) {
                owner[rule.as] = set.library;
                result[set.library] = result[set.library] || {status: 'passed', broken: 0, rules: 0};
            });
        });
        (evidence.theorems || []).forEach(function (theorem) {
            var source;
            if (theorem.kind === 'constraint') {
                source = owner[theorem.name.replace(/_holds$/, '')] || PROJECT;
            } else if (theorem.kind === 'meta') {
                source = METAMODEL;
            } else {
                return;
            }
            var entry = result[source] = result[source] || {status: 'passed', broken: 0, rules: 0};
            entry.rules += 1;
            if (theorem.status === 'failed') {
                entry.broken += (theorem.brokenBy || []).length;
                if (entry.status === 'passed') {
                    entry.status = 'failed';
                }
            } else if (theorem.status !== 'proved') {
                entry.status = 'error';
            }
        });
        Object.keys(result).forEach(function (source) {
            if (evidence.status === 'error' || generatorFailed) {
                result[source].status = 'error';
            }
        });
        return result;
    }

    return {keysOf: keysOf, join: join, theoryFor: theoryFor, translate: translate, targetTypes: targetTypes,
        bySource: bySource, PROJECT: PROJECT, METAMODEL: METAMODEL};
}));
