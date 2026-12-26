/*globals leanVerdicts*/
'use strict';

const WORDS = {
    passed: '✓ Holds', failed: '✗ Broken', error: '! No verdict', queued: '… Waiting',
    checking: '… Checking', none: '– No evidence'
};
const params = new URLSearchParams(location.search);
const $ = id => document.getElementById(id);
let projects = {};
let webgmeUrl = '';       // empty when the page is served by the WebGME server itself
let commits = [];
let selected = null;      // {commit, checkId}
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
const checks = () => projects[projectId()] || [];
const evidenceOf = (commit, checkId) => commit.evidence[checkId] || {status: 'none'};

function drawHistory() {
    const checks = projects[projectId()] || [];
    $('head').replaceChildren(el('th', {scope: 'col'}, 'Commit'),
        ...checks.map(check => el('th', {scope: 'col'}, check.title)));
    $('commits').replaceChildren(...commits.map(commit => el('tr', {class: commit.hash === linked ? 'linked' : undefined},
        el('td', {}, el('div', {}, commit.message),
            el('div', {class: 'quiet'}, el('code', {}, commit.hash.slice(0, 8)), ' · ' +
                new Date(commit.time).toLocaleString() + ' · ' + commit.updater.join(', '))),
        ...checks.map(check => {
            const result = evidenceOf(commit, check.id);
            return el('td', {}, el('button', {
                class: result.status,
                'data-key': commit.hash + check.id,
                'aria-pressed': String(!!selected && selected.commit === commit.hash && selected.checkId === check.id),
                onclick: () => {
                    selected = {commit: commit.hash, checkId: check.id};
                    refresh();
                }
            }, WORDS[result.status]), result.reused ? el('div', {class: 'quiet'}, 'earlier result reused') : null);
        })
    )));
}

const MARKS = {holds: ['✓ ', 'proved'], broken: ['✗ ', 'failed'], invalid: ['! ', 'failed'], 'not-shown': ['? ', 'queued'], 'no-verdict': ['? ', 'queued']};

// One rule: what it says about this model, and under it what it means for every model.
function constraintRow(item) {
    const [mark, tone] = MARKS[item.verdict];
    return el('div', {class: 'rule'}, el('div', {class: tone}, mark + item.name + ': ' + item.label),
        item.rule ? el('code', {}, item.rule) : null,
        item.detail ? el('div', {}, item.detail) : null,
        item.brokenBy.length ? el('details', item.brokenBy.length <= 5 ? {open: ''} : {},
            el('summary', {}, 'Where'),
            el('ul', {}, ...item.brokenBy.map(node =>
                el('li', {}, (node.name || 'unnamed') + ' ', el('code', {}, node.id))))) : null,
        ...item.meanings.map(meaning => el('div', {}, el('b', {}, 'In every model: '), meaning)),
        item.toolError ? el('div', {class: 'queued'}, item.toolError) : null);
}

function metaFailures(theorems) {
    const groups = new Map();
    theorems.filter(item => item.kind === 'meta' && item.status === 'failed').forEach(item => {
        groups.set(item.statement, (groups.get(item.statement) || []).concat(item.node));
    });
    return [...groups].map(([statement, nodes]) => el('details', {},
        el('summary', {class: 'failed'}, statement + ' (' + nodes.length + ')'),
        el('pre', {}, nodes.join('\n'))));
}

async function drawDetail() {
    const commit = selected && commits.find(item => item.hash === selected.commit);
    const check = commit && (projects[projectId()] || []).find(item => item.id === selected.checkId);
    if (!check) {
        return;
    }
    const result = evidenceOf(commit, check.id);
    const key = [commit.hash, check.id, result.status, result.inputHash].join();
    if (key === shown) {
        return;
    }
    const title = el('h2', {}, check.title);
    const status = el('div', {class: result.status}, WORDS[result.status]);
    if (!result.inputHash) {
        const pending = result.status === 'queued' || result.status === 'checking';
        shown = key;
        $('detail').replaceChildren(title, status,
            result.error ? el('pre', {}, result.error) : el('p', {class: 'quiet'}, {
                none: 'This commit has not been checked.', queued: 'Waiting for earlier commits.'
            }[result.status] || 'Lean is working on it.'),
            pending ? null : el('button', {onclick: () => request(commit.hash, check.id)}, 'Check this commit'));
        return;
    }
    const proof = await getJson('api/proofs/' + result.inputHash);
    const of = kind => proof.theorems.filter(item => item.kind === kind);
    const proved = list => list.filter(item => item.status === 'proved').length;
    shown = key;
    $('detail').replaceChildren(title, status,
        el('dl', {},
            el('dt', {}, 'Commit'), el('dd', {}, el('code', {}, commit.hash)),
            el('dt', {}, 'Model version'), el('dd', {}, el('code', {}, commit.root)),
            el('dt', {}, 'Checked part'), el('dd', {}, proof.nodeName + ' ', el('code', {}, proof.nodePath)),
            el('dt', {}, 'Lean input'), el('dd', {}, el('code', {}, proof._id)),
            el('dt', {}, 'First checked'), el('dd', {}, new Date(proof.startedAt).toLocaleString() + ', ' +
                proof.seconds.toFixed(1) + ' s, ' + proof.inputs.toolchain),
            el('dt', {}, 'Also covers'), el('dd', {}, (proof.commits.length - 1) + ' other commit(s)')),
        el('a', {href: webgmeUrl + '/rest/blob/download/' + proof.artifact}, 'Download the Lean files'),
        el('h3', {}, 'Constraints: ' + proved(of('constraint')) + ' of ' + of('constraint').length + ' hold'),
        ...leanVerdicts.ofEvidence(proof).map(constraintRow),
        el('h3', {}, proof.constraintsOnly ? 'Metamodel rules: not part of this check' :
            'Metamodel rules: ' + proved(of('meta')) + ' of ' + of('meta').length + ' hold'),
        ...metaFailures(proof.theorems),
        el('h3', {}, 'Generator self-checks: ' + proved(of('generator')) + ' of ' + of('generator').length + ' passed'));
}

async function request(commitHash, checkId) {
    await fetch('api/check', {
        method: 'POST', headers: {'Content-Type': 'application/json'},
        body: JSON.stringify({projectId: projectId(), commitHash, checkId})
    });
    refresh();
}

async function refresh() {
    try {
        const next = await getJson('api/commits?project=' + encodeURIComponent(projectId()));
        const focused = document.activeElement && document.activeElement.dataset.key;
        commits = next;
        if (linked && !selected && checks().length && commits.some(commit => commit.hash === linked)) {
            selected = {commit: linked, checkId: checks()[0].id};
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
        projects = setup.projects;
        webgmeUrl = location.pathname.endsWith('/evidence/') ? '' : setup.webgmeUrl;
        const wanted = params.get('project');
        const ids = Object.keys(projects);
        if (wanted && !projects[wanted]) {
            $('notice').textContent = 'No checks are set up for ' + wanted + '.';
            $('project').parentNode.hidden = true;
            return;
        }
        $('project').replaceChildren(...ids.map(id => el('option', {value: id}, id)));
        $('project').value = wanted || ids[0];
        $('project').addEventListener('change', () => {
            selected = null;
            linked = null;
            shown = '';
            $('detail').replaceChildren(el('p', {class: 'quiet'}, 'Choose a result to see its theorems.'));
            refresh();
        });
        await refresh();
        setInterval(refresh, 2500);
    } catch (err) {
        $('notice').textContent = err.message;
    }
}());
