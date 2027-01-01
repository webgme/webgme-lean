/*globals leanVerdicts*/
'use strict';

// One column per source of rules: the project's own, each library's, and the metamodel's (docs/evidence-store.md).
const PROJECT = 'Project';
const METAMODEL = 'Metamodel';
const WAITING = {queued: '… Waiting', checking: '… Checking', none: '– No evidence'};
const params = new URLSearchParams(location.search);
const $ = id => document.getElementById(id);
let webgmeUrl = '';       // empty when the page is served by the WebGME server itself
let commits = [];
let selected = null;      // {commit, source}
let shown = '';           // what the detail pane currently shows
let linked = params.get('commit');  // the commit a notification links to, shown first

// Model text is only ever set as text, never as HTML.
function el(tag, attributes, ...children) {
    const node = document.createElement(tag);
    Object.entries(attributes || {}).forEach(([key, value]) => {
        if (key.startsWith('on')) {
            node.addEventListener(key.slice(2), value);
        } else if (value !== undefined && value !== false) {
            node.setAttribute(key, value);
        }
    });
    node.append(...children.filter(child => child !== null && child !== undefined));
    return node;
}

async function getJson(url) {
    const response = await fetch(url);
    if (!response.ok) {
        throw new Error((await response.json().catch(() => ({}))).error || 'The evidence service is not answering.');
    }
    return response.json();
}

const projectId = () => $('project').value;

// Project first, then the libraries by name, then the metamodel.
function columns() {
    const names = new Set();
    commits.forEach(commit => Object.keys(commit.evidence.sources || {}).forEach(name => names.add(name)));
    const rank = name => (name === PROJECT ? 0 : name === METAMODEL ? 2 : 1);
    return [...names].sort((a, b) => rank(a) - rank(b) || a.localeCompare(b));
}

const title = source => (source === PROJECT || source === METAMODEL ? source : 'Library ' + source);

// What a cell says: the source's verdict over the checked elements.
function cell(commit, source) {
    const evidence = commit.evidence;
    if (WAITING[evidence.status]) {
        return {status: evidence.status === 'none' ? 'none' : 'queued', text: WAITING[evidence.status]};
    }
    const result = evidence.sources[source];
    if (!result) {
        return {status: 'none', text: '–'};
    }
    if (result.status === 'passed') {
        return {status: 'passed', text: '✓ Holds', note: result.of > 1 ? 'in all ' + result.of : ''};
    }
    if (result.status === 'failed') {
        return {status: 'failed', text: '✗ Broken', note: 'in ' + result.failedIn + ' of ' + result.of};
    }
    return {status: 'error', text: '! No verdict'};
}

function drawHistory() {
    const sources = columns();
    $('head').replaceChildren(el('th', {scope: 'col'}, 'Commit'),
        ...sources.map(source => el('th', {scope: 'col'}, title(source))));
    $('commits').replaceChildren(...commits.map(commit => el('tr', {class: commit.hash === linked ? 'linked' : undefined},
        el('td', {}, el('div', {}, commit.message),
            el('div', {class: 'quiet'}, el('code', {}, commit.hash.slice(1, 8)), ' · ' +
                new Date(commit.time).toLocaleString() + ' · ' + commit.updater.join(', ')),
            commit.evidence.targets ? el('div', {class: 'quiet'}, commit.evidence.targets + ' checked, ' +
                commit.evidence.reused + ' reused') : null,
            commit.evidence.error ? el('div', {class: 'error'}, commit.evidence.error) : null),
        ...sources.map(source => {
            const shownCell = cell(commit, source);
            return el('td', {}, el('button', {
                class: shownCell.status,
                'data-key': commit.hash + source,
                'aria-pressed': String(!!selected && selected.commit === commit.hash && selected.source === source),
                onclick: () => {
                    selected = {commit: commit.hash, source: source};
                    refresh();
                }
            }, shownCell.text), shownCell.note ? el('div', {class: 'quiet'}, shownCell.note) : null);
        })
    )));
}

const MARKS = {holds: ['✓ ', 'proved'], broken: ['✗ ', 'failed'], invalid: ['! ', 'failed'], 'not-shown': ['? ', 'queued'], 'no-verdict': ['? ', 'queued']};

// Opens the editor at this commit on the element's parent, with the element selected. Paths go only into the link;
// the page shows where an element is by names.
function showLink(commitHash, node) {
    if (!node.parent) {
        return null;
    }
    const query = new URLSearchParams({project: projectId(), commit: commitHash, node: node.parent, selection: node.id});
    return el('a', {href: webgmeUrl + '/?' + query, target: '_blank', rel: 'noopener', class: 'show'}, 'show in WebGME');
}

// One rule: what it says about this model, and under it what it means for every model.
function constraintRow(item, commitHash) {
    const [mark, tone] = MARKS[item.verdict];
    return el('div', {class: 'rule'}, el('div', {class: tone}, mark + item.name + ': ' + item.label),
        item.rule ? el('code', {}, item.rule) : null,
        item.detail ? el('div', {}, item.detail) : null,
        item.brokenBy.length ? el('details', item.brokenBy.length <= 5 ? {open: ''} : {},
            el('summary', {}, 'Where'),
            el('ul', {}, ...item.brokenBy.map(node =>
                el('li', {}, (node.place || node.name || 'unnamed') + ' ', showLink(commitHash, node))))) : null,
        // Each rule form comes with theorems about every model, proved once by Lean with the rule (docs/evidence-store.md).
        item.meanings.length ? el('details', {class: 'meaning'},
            el('summary', {}, 'What this rule means, proved for every model'),
            ...item.meanings.map(meaning => el('p', {}, meaning))) : null,
        item.toolError ? el('div', {class: 'queued'}, item.toolError) : null);
}

function metaFailures(theorems, element) {
    const groups = new Map();
    theorems.filter(item => item.kind === 'meta' && item.status === 'failed').forEach(item => {
        groups.set(item.statement, (groups.get(item.statement) || []).concat(item.place || element));
    });
    return [...groups].map(([statement, places]) => el('details', {},
        el('summary', {class: 'failed'}, statement + ' (' + places.length + ')'),
        el('ul', {}, ...places.map(place => el('li', {}, place)))));
}

// The rules of one source in one element's proof.
function rulesOf(proof, source, commitHash, element) {
    if (source === METAMODEL) {
        const meta = proof.theorems.filter(item => item.kind === 'meta');
        return [el('div', {class: 'quiet'}, meta.filter(item => item.status === 'proved').length + ' of ' + meta.length +
            ' metamodel rules hold'), ...metaFailures(proof.theorems, element)];
    }
    const byLibrary = {};
    const original = {};
    (proof.librarySets || []).forEach(set => set.rules.forEach(rule => {
        byLibrary[rule.as] = set.library;
        original[rule.as] = rule.name;
    }));
    // Under the library's own column its rules go by the names the library gave them.
    return leanVerdicts.ofEvidence(proof)
        .filter(item => (byLibrary[item.name] || PROJECT) === source)
        .map(item => constraintRow(Object.assign({}, item, {name: original[item.name] || item.name}), commitHash));
}

const WORDS = {passed: '✓ Holds', failed: '✗ Broken', error: '! No verdict', checking: '… Checking'};

async function drawDetail() {
    const commit = selected && commits.find(item => item.hash === selected.commit);
    if (!commit) {
        return;
    }
    const source = selected.source;
    const key = [commit.hash, source, commit.evidence.status, JSON.stringify(commit.evidence.sources[source] || {})].join();
    if (key === shown) {
        return;
    }
    const heading = [el('h2', {}, title(source)),
        el('div', {class: 'quiet'}, 'Commit ', el('code', {}, commit.hash.slice(1, 8)), ' · ' + commit.message)];
    if (WAITING[commit.evidence.status]) {
        shown = key;
        $('detail').replaceChildren(...heading, el('p', {class: 'quiet'}, commit.evidence.status === 'none' ?
            'This commit has not been checked.' : 'Lean is working on it.'),
        commit.evidence.status === 'none' ? el('button', {onclick: () => request(commit.hash)}, 'Check this commit') : null);
        return;
    }
    const elements = (await getJson('api/commit?project=' + encodeURIComponent(projectId()) +
        '&commit=' + encodeURIComponent(commit.hash))).filter(item => item.sources[source]);
    shown = key;
    $('detail').replaceChildren(...heading,
        el('p', {class: 'quiet'}, elements.length === 1 ? 'Checked on one element.' :
            'Checked on ' + elements.length + ' elements; broken ones first.'),
        ...elements.sort((a, b) => (a.sources[source].status === 'passed') - (b.sources[source].status === 'passed'))
            .map(item => {
                const mine = item.sources[source];
                const body = el('div', {class: 'target-body'});
                const details = el('details', mine.status === 'passed' ? {} : {open: ''},
                    el('summary', {}, el('span', {class: mine.status}, WORDS[mine.status] || mine.status),
                        ' ' + (item.place || item.name || 'unnamed'),
                        el('span', {class: 'quiet'}, ' ' + item.type + (item.reused ? ' · earlier result reused' : '')), ' ',
                        showLink(commit.hash, {id: item.node, parent: item.parent})),
                    body);
                const fill = async () => {
                    if (body.dataset.filled) {
                        return;
                    }
                    body.dataset.filled = 'yes';
                    if (!item.inputHash) {
                        body.append(el('pre', {}, item.error || 'No result.'));
                        return;
                    }
                    const proof = await getJson('api/proofs/' + item.inputHash);
                    body.append(...rulesOf(proof, source, commit.hash, item.name || 'unnamed'),
                        el('div', {class: 'quiet'}, 'Lean input ', el('code', {}, proof._id.slice(0, 12)), ', first checked ' +
                            new Date(proof.startedAt).toLocaleString() + ' in ' + proof.seconds.toFixed(1) + ' s · ',
                        // The store keeps the record; a proof stored before it did points to WebGME's blob storage.
                        proof.record ? el('a', {href: 'api/proofs/' + proof._id + '/record'}, 'Download for rechecking') :
                            el('a', {href: webgmeUrl + '/rest/blob/download/' + proof.artifact}, proof.recheck ? 'Download for rechecking' : 'Lean files')),
                    // The record holds the Lean project as it ran and a script that rechecks the claims (docs/rechecking.md).
                    proof.recheck ? el('div', {class: 'quiet'}, 'To recheck without WebGME: unpack it and run ',
                        el('code', {}, 'bash ' + proof.recheck), ' with Lean installed.') : null);
                };
                details.addEventListener('toggle', () => details.open && fill());
                if (details.open) {
                    fill();
                }
                return details;
            }));
}

async function request(commitHash) {
    await fetch('api/check', {
        method: 'POST', headers: {'Content-Type': 'application/json'},
        body: JSON.stringify({projectId: projectId(), commitHash})
    });
    refresh();
}

async function refresh() {
    try {
        const next = await getJson('api/commits?project=' + encodeURIComponent(projectId()));
        const focused = document.activeElement && document.activeElement.dataset.key;
        commits = next;
        const target = linked && commits.find(commit => commit.hash === linked);
        if (target && !selected && columns().length) {
            const broken = columns().find(source => cell(target, source).status === 'failed');
            selected = {commit: linked, source: broken || columns()[0]};
        }
        drawHistory();
        const row = document.querySelector('tr.linked');
        if (row && !row.dataset.seen) {
            row.dataset.seen = 'yes';
            row.scrollIntoView({block: 'center'});
        }
        if (focused) {
            const button = document.querySelector('[data-key="' + CSS.escape(focused) + '"]');
            button && button.focus();
        }
        await drawDetail();
        $('notice').textContent = '';
    } catch (err) {
        $('notice').textContent = err.message;
    }
}

(async function start() {
    try {
        const setup = await getJson('api/projects');
        webgmeUrl = location.pathname.endsWith('/evidence/') ? '' : setup.webgmeUrl;
        const wanted = params.get('project');
        if (wanted && !setup.projects.includes(wanted)) {
            $('notice').textContent = 'The evidence service does not follow ' + wanted + '.';
            $('project').parentNode.hidden = true;
            return;
        }
        $('project').replaceChildren(...setup.projects.map(id => el('option', {value: id}, id)));
        $('project').value = wanted || setup.projects[0];
        $('project').addEventListener('change', () => {
            selected = null;
            linked = null;
            shown = '';
            $('detail').replaceChildren(el('p', {class: 'quiet'}, 'Choose a result to see its rules.'));
            refresh();
        });
        await refresh();
        setInterval(refresh, 2500);
    } catch (err) {
        $('notice').textContent = err.message;
    }
}());
