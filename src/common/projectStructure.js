/*globals define*/
/*eslint-env node, browser*/
/**
 * The structure of a WebGME project, checked in Lean before any rule (`WebGMELean.Structure`). Every rule takes for
 * granted that WebGME's core keeps a project in shape; these checks say whether it did, for the nodes the check relies
 * on, and they say nothing about a modeling language:
 *
 *   GuidsUnique  no two nodes share a GUID
 *   NoLoops      following containers and bases from a node never returns to it
 *   Containers   only the root has no container, there is one root, and every container is there
 *   Bases        only the root, the FCO and the roots of libraries have no base, there is one FCO, and every base
 *                is there
 *
 * Each holds or is broken by a theorem that Lean accepts. A broken one names the nodes, each with a proof of its own.
 * The table given to Lean is a search tree by GUID, built here; Lean checks whatever it is given, so a mistake here
 * cannot make a broken project pass.
 */
(function (factory) {
    if (typeof define === 'function' && define.amd) {
        define([], factory);
    } else if (typeof module === 'object' && module.exports) {
        module.exports = factory();
    }
}(function () {
    'use strict';

    var NS = 'WebGMELean.Structure.';
    var PART = 128;
    var SHOWN = 10;
    var KINDS = {root: true, fco: true, libraryRoot: true, node: true};

    // `lean`: the name of the claim in WebGMELean.Structure.
    var RULES = [
        {name: 'GuidsUnique', lean: 'Unique', statement: 'No two nodes share a GUID.'},
        {name: 'NoLoops', lean: 'NoLoops', statement: 'Following containers and bases from a node never returns to it.'},
        {name: 'Containers', lean: 'Containers', statement: 'Only the root has no container, there is one root, and every container is in the project.'},
        {name: 'Bases', lean: 'Bases', statement: 'Only the root, the FCO and the roots of libraries have no base, there is one FCO, and every ' +
            'base is in the project.'}
    ];

    /** A GUID as WebGME writes it, as 32 hex digits. */
    function guidHex(guid) {
        var hex = String(guid || '').replace(/-/g, '').toLowerCase();
        if (!/^[0-9a-f]{32}$/.test(hex)) {
            throw new Error('"' + guid + '" is not a GUID.');
        }
        return hex;
    }

    /** A GUID as a Lean number. */
    function guidNumber(guid) {
        return '0x' + guidHex(guid);
    }

    /** As WebGME writes it: 8-4-4-4-12 hex digits. */
    function guidText(guid) {
        var hex = guidHex(guid);
        return hex.substr(0, 8) + '-' + hex.substr(8, 4) + '-' + hex.substr(12, 4) + '-' + hex.substr(16, 4) + '-' + hex.substr(20);
    }

    function optionTerm(guid) {
        return guid ? '(some ' + guidNumber(guid) + ')' : 'none';
    }

    function entryTerm(entry) {
        return '⟨' + guidNumber(entry.guid) + ', ' + optionTerm(entry.parent) + ', ' + optionTerm(entry.base) + ', .' + entry.kind +
            ', ' + entry.rank + '⟩';
    }

    /**
     * The table and the four claims for Lean. `entries`: one per node, {path, guid, parent, base, kind}, where parent and
     * base are GUIDs or null and kind is root, fco, libraryRoot or node.
     */
    function program(entries) {
        var sorted = entries.map(function (entry) {
            if (!KINDS[entry.kind]) {
                throw new Error('Unknown kind of node: ' + entry.kind);
            }
            return {path: entry.path, guid: guidHex(entry.guid), parent: entry.parent ? guidHex(entry.parent) : null,
                base: entry.base ? guidHex(entry.base) : null, kind: entry.kind, rank: 0};
        }).sort(function (a, b) {
            return a.guid < b.guid ? -1 : a.guid > b.guid ? 1 : 0;
        });
        var parts = [];
        var paths = {};
        sorted.forEach(function (entry) {
            paths[guidText(entry.guid)] = paths[guidText(entry.guid)] || entry.path;
        });

        // What Lean's `Table.find` finds: the same tree, searched the same way.
        function find(guid, from, to) {
            var mid;
            from = from || 0;
            to = to === undefined ? sorted.length : to;
            if (from === to) {
                return null;
            }
            mid = Math.floor((from + to) / 2);
            if (guid < sorted[mid].guid) {
                return find(guid, from, mid);
            }
            if (sorted[mid].guid < guid) {
                return find(guid, mid + 1, to);
            }
            return sorted[mid];
        }

        // Duplicate GUIDs: the table is sorted, so they sit side by side.
        var duplicates = [];
        sorted.forEach(function (entry, i) {
            if (i && sorted[i - 1].guid === entry.guid && duplicates.indexOf(entry.guid) === -1) {
                duplicates.push(entry.guid);
            }
        });

        // Ranks, and a loop if there is one: a walk up through containers and bases, as `find` sees them.
        var state = {};
        var loop = null;
        function rank(entry, trail) {
            var key = entry.guid;
            var up = [entry.parent, entry.base].filter(Boolean);
            var best = 0;
            if (state[key] === 'done') {
                return entry.rank;
            }
            if (state[key] === 'open') {
                if (!loop) {
                    loop = trail.slice(trail.indexOf(key)).concat([key]);
                }
                return 0;
            }
            state[key] = 'open';
            trail.push(key);
            up.forEach(function (guid) {
                var next = find(guid);
                // One that is missing counts as rank 0 (WebGMELean.Structure.below).
                best = Math.max(best, (next && next.guid === guid ? rank(next, trail) : 0) + 1);
            });
            trail.pop();
            state[key] = 'done';
            entry.rank = best;
            return best;
        }
        sorted.forEach(function (entry) {
            if (find(entry.guid) === entry) {
                rank(entry, []);
            }
        });

        function define(suffix, term) {
            parts.push('def _structure' + suffix + ' : ' + NS + 'Table :=\n  ' + term);
            return '_structure' + suffix;
        }
        function build(from, to, within) {
            var mid = Math.floor((from + to) / 2);
            if (from === to) {
                return '.nil';
            }
            if (!within && to - from <= PART) {
                return define('_' + from, build(from, to, true));
            }
            return '(.node ' + entryTerm(sorted[mid]) + '  -- ' + (sorted[mid].path || '/') + '\n    ' +
                build(from, mid, within) + '\n    ' + build(mid + 1, to, within) + ')';
        }
        define('', build(0, sorted.length, sorted.length <= PART));

        var table = '_structure';
        var list = table + '.toList';
        var theorems = [];
        var verdicts = {};
        // NoLoops needs a search tree, which repeated GUIDs break.

        function state1(name, holds, nodes) {
            verdicts[name] = {holds: holds, nodes: nodes};
        }
        function axioms(name) {
            theorems.push('#print axioms ' + name);
            theorems.push('');
        }
        function pathOf(guid) {
            var found = find(guid);
            return found && found.guid === guid ? found.path : guidText(guid);
        }

        // GuidsUnique
        if (!duplicates.length) {
            theorems.push('/-- ' + RULES[0].statement + ' -/');
            theorems.push('theorem Structure_GuidsUnique : ' + NS + 'Unique ' + table + ' :=\n  ' + NS + 'unique_of ' +
                table + ' (by decide +kernel)');
            axioms('Structure_GuidsUnique');
            state1('GuidsUnique', true, []);
        } else {
            duplicates.slice(0, SHOWN).forEach(function (guid, i) {
                theorems.push('/-- Two or more nodes have the GUID ' + guidText(guid) + '. -/');
                theorems.push('theorem Structure_GuidsUnique_broken_at_' + (i + 1) + ' : 2 ≤ (' + list + '.map ' + NS +
                    'Entry.key).count ' + guidNumber(guid) + ' := by decide +kernel');
                axioms('Structure_GuidsUnique_broken_at_' + (i + 1));
            });
            theorems.push('theorem Structure_GuidsUnique_broken : ¬ ' + NS + 'Unique ' + table + ' :=\n  ' + NS + 'not_unique ' +
                table + ' _ Structure_GuidsUnique_broken_at_1');
            axioms('Structure_GuidsUnique_broken');
            state1('GuidsUnique', false, sorted.filter(function (entry) {
                return duplicates.indexOf(entry.guid) !== -1;
            }).map(function (entry) { return entry.path; }));
        }

        // NoLoops: ranks prove it; with GUIDs that repeat, a node is not found under its own GUID, and there are no ranks.
        if (loop) {
            theorems.push('/-- Following containers and bases leads from ' + pathOf(loop[0]) + ' back to it: ' +
                loop.map(pathOf).join(' → ') + '. -/');
            theorems.push('theorem Structure_NoLoops_broken : ¬ ' + NS + 'NoLoops ' + table + ' :=\n  ' + NS + 'loop ' + table + ' ' +
                guidNumber(loop[0]) + ' ' + guidNumber(loop[1]) + ' [' + loop.slice(2).map(guidNumber).join(', ') +
                '] (by decide +kernel) (by decide)');
            axioms('Structure_NoLoops_broken');
            state1('NoLoops', false, loop.slice(0, -1).map(pathOf));
        } else if (!duplicates.length) {
            theorems.push('/-- ' + RULES[1].statement + ' -/');
            theorems.push('theorem Structure_NoLoops : ' + NS + 'NoLoops ' + table + ' :=\n  ' + NS + 'noLoops_of ' + table +
                ' (by decide +kernel)');
            axioms('Structure_NoLoops');
            state1('NoLoops', true, []);
        } else {
            state1('NoLoops', null, []);
        }

        // Containers and Bases: one theorem for each node that breaks them, up to SHOWN.
        function linked(name, field, kindOk, kindText, single, countName) {
            var broken = [];
            var count = sorted.filter(function (entry) { return entry.kind === single; }).length;
            sorted.forEach(function (entry) {
                var target = entry[field];
                var found = target && find(target);
                if (!kindOk(entry, !target)) {
                    broken.push({entry: entry, why: 'kind'});
                } else if (target && !(found && found.guid === target)) {
                    broken.push({entry: entry, why: 'missing'});
                }
            });
            if (!broken.length && count === 1) {
                theorems.push('/-- ' + RULES.filter(function (rule) { return rule.name === name; })[0].statement + ' -/');
                theorems.push('theorem Structure_' + name + ' : ' + NS + name + ' ' + table + ' :=\n  ' + NS + name.toLowerCase() +
                    '_of ' + table + ' (by decide +kernel)');
                axioms('Structure_' + name);
                state1(name, true, []);
                return;
            }
            var proofs = [];
            broken.slice(0, SHOWN).forEach(function (item, i) {
                var at = 'Structure_' + name + '_broken_at_' + (i + 1);
                var e = entryTerm(item.entry);
                theorems.push('/-- ' + (item.entry.path || '/') + ': ' + (item.why === 'kind' ? kindText : 'its ' +
                    (field === 'parent' ? 'container' : 'base') + ' is not in the project') + '. -/');
                if (item.why === 'kind') {
                    theorems.push('theorem ' + at + ' : (' + e + ' : ' + NS + 'Entry) ∈ ' + list + ' ∧ ¬ ((' + e + ' : ' + NS + 'Entry).' +
                        field + ' = none ↔ ' + kindProp(name, e) + ') := by decide +kernel');
                    proofs.push(NS + 'not_' + name.toLowerCase() + '_kind ' + table + ' _ ' + at + '.1 ' + at + '.2');
                } else {
                    theorems.push('theorem ' + at + ' : (' + e + ' : ' + NS + 'Entry) ∈ ' + list + ' ∧ ∀ f ∈ ' + list + ', f.key ≠ ' +
                        guidNumber(item.entry[field]) + ' := by decide +kernel');
                    proofs.push(NS + 'not_' + name.toLowerCase() + '_missing ' + table + ' _ _ ' + at + '.1 rfl ' + at + '.2');
                }
                axioms(at);
            });
            if (count !== 1) {
                proofs.push(NS + 'not_' + name.toLowerCase() + '_' + countName + ' ' + table + ' (by decide +kernel)');
            }
            theorems.push('theorem Structure_' + name + '_broken : ¬ ' + NS + name + ' ' + table + ' :=\n  ' + proofs[0]);
            axioms('Structure_' + name + '_broken');
            state1(name, false, broken.map(function (item) { return item.entry.path; }).concat(count === 1 ? [] :
                sorted.filter(function (entry) { return entry.kind === single; }).map(function (entry) { return entry.path; })));
        }
        function kindProp(name, e) {
            return name === 'Containers' ? '(' + e + ' : ' + NS + 'Entry).kind = .root' : '(' + e + ' : ' + NS + 'Entry).kind ≠ .node';
        }
        linked('Containers', 'parent', function (entry, none) {
            return none === (entry.kind === 'root');
        }, 'only the root has no container', 'root', 'roots');
        linked('Bases', 'base', function (entry, none) {
            return none === (entry.kind !== 'node');
        }, 'only the root, the FCO and the roots of libraries have no base', 'fco', 'fcos');

        // A project in shape: one pass proves all four (WebGMELean.Structure.healthy), and each claim is a part of it.
        if (RULES.every(function (rule) { return verdicts[rule.name].holds === true; })) {
            theorems = ['/-- The project is in shape: one pass over the table. -/',
                'theorem Structure_healthy : ' + RULES.map(function (rule) { return NS + rule.lean + ' ' + table; }).join(' ∧ ') +
                ' :=\n  ' + NS + 'healthy_ok ' + table + ' (by decide +kernel)', ''];
            RULES.forEach(function (rule, i) {
                theorems.push('/-- ' + rule.statement + ' -/');
                theorems.push('theorem Structure_' + rule.name + ' : ' + NS + rule.lean + ' ' + table + ' := Structure_healthy' +
                    ['.1', '.2.1', '.2.2.1', '.2.2.2'][i]);
                axioms('Structure_' + rule.name);
            });
        }

        return {
            source: ['import WebGMELean.Structure', '', '/-! The nodes a check relies on, by GUID, with their containers and bases. -/',
                '', 'set_option autoImplicit false', '', 'namespace ProjectStructure', '', parts.join('\n\n'), ''].concat(theorems, ['end ProjectStructure', '']).join('\n'),
            verdicts: verdicts,
            paths: paths,
            nodeCount: sorted.length
        };
    }

    // Accepted with Lean's own axioms only, and no error ahead of the answer since the one before: a theorem whose
    // statement Lean could not read is still added, and then names no axiom.
    function axiomsOk(log, name) {
        var text = String(log || '').replace(/\r?\n\s*/g, ' ');
        var match = new RegExp('\'(?:[^\'\\s]*\\.)?' + name + '\' (does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])').exec(text);
        var answers = /'[^'\s]+' (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])/g;
        var from = 0;
        var answer;
        if (!match) {
            return false;
        }
        while ((answer = answers.exec(text)) && answer.index < match.index) {
            from = answer.index + answer[0].length;
        }
        return !/:\d+:\d+: error/.test(text.slice(from, match.index)) &&
            (match[2] || '').split(',').map(function (item) { return item.trim(); }).every(function (item) {
                return !item || item === 'propext' || item === 'Classical.choice' || item === 'Quot.sound';
            });
    }

    /**
     * What Lean said about each claim: holds, broken, or unknown (no proof was accepted, or GUIDs repeat, so NoLoops is
     * not decided). `nodes`: the paths of the nodes that break it.
     */
    function results(prog, log) {
        return RULES.map(function (rule) {
            var verdict = prog.verdicts[rule.name];
            var theorem = 'Structure_' + rule.name + (verdict.holds ? '' : '_broken');
            var proved = verdict.holds !== null && axiomsOk(log, theorem);
            return {
                name: rule.name,
                statement: rule.statement,
                verdict: proved ? (verdict.holds ? 'holds' : 'broken') : 'unknown',
                theorem: proved ? theorem : null,
                nodes: verdict.holds === false ? verdict.nodes : []
            };
        });
    }

    return {
        RULES: RULES,
        guidHex: guidHex,
        guidNumber: guidNumber,
        guidText: guidText,
        program: program,
        results: results
    };
}));
