/*globals define*/
/*eslint-env node*/
/**
 * What a run record needs so that anyone can recheck its claims with Lean alone, away from WebGME
 * (docs/rechecking.md): the Lean project as it ran, the theorems the evidence claims, and a script.
 * The script builds the project, asks Lean which axioms each claimed theorem rests on, and accepts a claim only if
 * Lean knows the theorem and it rests on the standard axioms alone, the same test the plugin applies.
 */
(function (root, factory) {
    if (typeof module === 'object' && module && module.exports) {
        module.exports = factory(require('fs'), require('path'));
    } else if (typeof define === 'function' && define.amd) {
        define(['fs', 'path'], factory);
    }
}(this, function (fs, path) {
'use strict';

const FOLDER = 'recheck';
// The generated modules, in the order the plugin runs them. Domain and Constraints hold no claims of their own.
const MODULES = ['Domain', 'Constraints', 'Structure', 'Check', 'Verdict', 'General', 'Agree', 'Meaning', 'MetaMeaning'];
const LIBRARY_FILES = ['lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'WebGMELean.lean'];

/**
 * The theorems behind what the evidence says, each with what it stands for.
 * @param {object} evidence - evidence.json of a run
 * @returns {{theorem: string, about: string}[]}
 */
function claims(evidence) {
    const out = [];
    const seen = new Set();
    const add = (theorem, about) => {
        if (theorem && !seen.has(theorem)) {
            seen.add(theorem);
            out.push({theorem, about});
        }
    };
    (evidence.structure || []).forEach(item => add(item.theorem, 'project structure: ' + item.name + ' ' + item.verdict));
    (evidence.theorems || []).forEach(item => {
        if (item.status === 'proved') {
            add(item.name, item.kind + ' holds');
        } else if (item.kind === 'constraint' && item.status === 'failed') {
            add(item.refutedBy, item.name.replace(/_holds$/, '') + ' is broken');
            (item.locatedBy || []).forEach(name => add(name, item.name.replace(/_holds$/, '') + ' is broken exactly there'));
        }
    });
    (evidence.translation || []).filter(item => item.status === 'proved').forEach(item => {
        add(item.theorem, item.constraint + ': the Lean says what the rule says');
        add(item.parsed, item.constraint + ': the rule text parses to that rule');
    });
    (evidence.general || []).filter(item => item.status === 'proved')
        .forEach(item => add(item.name, item.constraint + ', for every model: ' + item.meaning));
    (evidence.meaning || []).filter(item => item.status === 'proved')
        .forEach(item => add(item.theorem, item.constraint + ': verdict from the rule text and its meaning'));
    const meta = evidence.metaMeaning || {};
    (meta.status === 'proved' ? meta.theorems || [] : [])
        .forEach(name => add(name, 'META rules: the verdict at this node from what the META means'));
    return out;
}

const SCRIPT = `#!/usr/bin/env bash
# Rechecks the claims of this run record with Lean alone (README.md). Needs elan; nothing else.
set -u
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
    echo "lake not found: install Lean through elan (https://lean-lang.org/install), then run this again."
    exit 2
fi
mkdir -p out
# Each claim under each namespace, and bare: the names Lean does not know here are only errors in the log.
prints=$(cut -f1 claims.tsv | while read -r claim; do
    # Quoted, for names with dots in them (concepts such as ALC_EP_Meta.SEAM.Context).
    echo "#print axioms «$claim»"
    while read -r ns; do echo "#print axioms $ns.«$claim»"; done < namespaces.txt
done)
for module in $(cat modules.txt); do
    imports=$(sed -n 's/^import //p' "Generated/$module.lean" | tr '\\n' ' ')
    echo "== $module: building what it imports"
    # shellcheck disable=SC2086
    lake build $imports > "out/$module.build.log" 2>&1 || echo "   building failed, see out/$module.build.log"
    echo "== $module: checking"
    { cat "Generated/$module.lean"; printf '\\n%s\\n' "$prints"; } > "out/$module.lean"
    lake env lean -DmaxErrors=0 "out/$module.lean" > "out/$module.log" 2>&1
done
# Each claim must be known to Lean and rest on the standard axioms only (no sorryAx, no added axiom).
awk -v namespaces="$(tr '\\n' ' ' < namespaces.txt)" '
    BEGIN { n = split(namespaces, ns, " "); allowed["propext"]; allowed["Classical.choice"]; allowed["Quot.sound"] }
    FNR == NR { split($0, f, "\\t"); order[++claims] = f[1]; about[f[1]] = f[2]; next }
    function strip(name,    i) {
        for (i = 1; i <= n; i++) if (index(name, ns[i] ".") == 1) return substr(name, length(ns[i]) + 2)
        return name
    }
    function finish(text,    name, list, parts, i, a) {
        name = text; sub(/^[^\\047]*\\047/, "", name); sub(/\\047.*/, "", name); gsub(/«|»/, "", name); name = strip(name)
        if (text ~ /does not depend on any axioms/) { seen[name] = 1; return }
        list = text; sub(/.*depends on axioms: *\\[/, "", list); sub(/\\].*/, "", list); gsub(/ /, "", list)
        split(list, parts, ",")
        seen[name] = 1
        for (i in parts) if (!(parts[i] in allowed) && index(bad[name] " ", " " parts[i] " ") == 0) { bad[name] = bad[name] " " parts[i] }
    }
    /depends on axioms|does not depend on any axioms/ { text = $0; open = ($0 ~ /depends on axioms: *\\[/ && $0 !~ /\\]/) ; if (!open) finish(text); next }
    open { text = text " " $0; if ($0 ~ /\\]/) { open = 0; finish(text) } }
    END {
        ok = 0
        for (i = 1; i <= claims; i++) {
            c = order[i]
            if (c in bad) printf "NOT ACCEPTED  %s  (rests on%s)  %s\\n", c, bad[c], about[c]
            else if (c in seen) { ok++; printf "ok            %s  %s\\n", c, about[c] }
            else printf "NOT FOUND     %s  %s\\n", c, about[c]
        }
        printf "\\n%d of %d claims rechecked.\\n", ok, claims
        exit (ok == claims ? 0 : 1)
    }' claims.tsv out/*.log
`;

function readme(info) {
    return [
        '# Rechecking this run record',
        '',
        'This folder holds the Lean project exactly as webgme-lean ran it for one element of one commit, and a script that',
        'rechecks every theorem the evidence claims, with Lean alone. More in webgme-lean\'s `docs/rechecking.md`.',
        '',
        '- Project: ' + (info.projectId || '?') + ', commit ' + (info.commitHash || '?') + ', element ' + (info.nodeName || '?') +
            ' (' + (info.nodePath || '') + ')',
        '- Lean: the version in `lean-toolchain`; elan installs it on the first run.',
        '',
        '## Run it',
        '',
        '```bash',
        'bash recheck.sh',
        '```',
        '',
        'It builds the library and the generated modules, then asks Lean which axioms each claimed theorem rests on.',
        'A claim is accepted when Lean knows the theorem and it rests on `propext`, `Classical.choice` and `Quot.sound`',
        'at most. A proof that failed would show `sorryAx`; a theorem that does not exist is reported as not found. The',
        'script ends with 0 only when every claim is accepted. Logs are in `out/`.',
        '',
        '## What is claimed',
        '',
        '`claims.tsv` lists each theorem with what it stands for. Read its statement in `Generated/`, for example',
        '`grep -n "theorem <name>" Generated/*.lean`. `X_broken` says rule X does not hold on this model, `X_broken_at`',
        'names exactly the elements where it breaks, `X_agrees` says the generated Lean of X says what the rule language',
        'says X means, and `X_means` or `X_withdrawn` hold for every model of the language.',
        '',
        '## What this does not check',
        '',
        '- That `Generated/Domain.lean` holds the model as WebGME stored it: the export from WebGME and the generator are',
        '  trusted. The generator\'s self-checks (`_kids_faithful`, `_ptr_faithful` and others among the claims) and the',
        '  agreement theorems narrow this, for the forms they cover.',
        '- The rule text and the model as JSON are next to this folder (`constraints.txt`, `model.json`) for comparison.',
        ''
    ].join('\n');
}

/**
 * The files of the recheck folder, under `recheck/`, for a run record.
 * @param {object} options
 * @param {string} options.leanDir - webgme-lean's Lean project, for the library and the project files
 * @param {object} options.modules - generated module name (MODULES) to its source, as the run wrote it
 * @param {string[]} options.namespaces - namespaces of the generated modules
 * @param {object} options.evidence - evidence.json of the run
 * @returns {object} path to text
 */
function files(options) {
    const out = {};
    const put = (name, text) => { out[FOLDER + '/' + name] = text; };
    LIBRARY_FILES.forEach(name => {
        const file = path.join(options.leanDir, name);
        if (fs.existsSync(file)) {
            put(name, fs.readFileSync(file, 'utf8'));
        }
    });
    fs.readdirSync(path.join(options.leanDir, 'WebGMELean')).filter(name => name.endsWith('.lean')).sort().forEach(name => {
        put('WebGMELean/' + name, fs.readFileSync(path.join(options.leanDir, 'WebGMELean', name), 'utf8'));
    });
    const present = MODULES.filter(name => options.modules[name]);
    present.forEach(name => put('Generated/' + name + '.lean', options.modules[name]));
    const list = claims(options.evidence || {});
    put('modules.txt', present.filter(name => name !== 'Domain' && name !== 'Constraints').join('\n') + '\n');
    put('namespaces.txt', options.namespaces.filter(Boolean).join('\n') + '\n');
    put('claims.tsv', list.map(item => item.theorem + '\t' + item.about.replace(/[\t\n]+/g, ' ')).join('\n') + '\n');
    put('recheck.sh', SCRIPT);
    put('README.md', readme(options.evidence || {}));
    return out;
}

return {claims, files, FOLDER, MODULES};
}));
