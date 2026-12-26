'use strict';

const path = require('path');
const express = require('express');

const COMMIT_HASH = /^#[0-9a-f]{40}$/;
// How many commits the page lists, and how far back missed commits are looked for.
const HISTORY = 100;

/**
 * The evidence service: WebGME posts each commit to /webhook, the service finds or makes the proof
 * for it, and the page at / shows which commit has which evidence. See docs/evidence-store.md.
 *
 * @param {object} options
 * @param {object} options.store - from store.js
 * @param {object} options.webgme - from webgme.js
 * @param {object[]} options.checks - {id, title, projectId, node, scope, text}
 * @param {string} [options.webgmeUrl] - WebGME's address for links when the page is opened directly
 * @param {boolean} [options.notify=true] - tell the clients that have the project open when a commit's
 *     results are in (needs webgme.notify, WebGME's POST .../notification)
 * @param {string} [options.pageUrl='/evidence/'] - where users open the page, for the message
 * @param {function} [options.log]
 */
function createService(options) {
    const {store, webgme, checks} = options;
    const log = options.log || (() => {});
    const queue = [];
    let working = null;
    let stopped = false;

    const checksOf = projectId => checks.filter(check => check.projectId === projectId);
    const notifying = options.notify !== false && typeof webgme.notify === 'function';
    const WORD = {passed: 'holds', failed: 'broken', error: 'no verdict'};

    // One message per commit whose checks are all done. It is sent only when nothing else of the project
    // is waiting, so catching up on many commits ends in one message, about the newest.
    async function notify(projectId, commitHash) {
        const rows = [];
        for (const check of checksOf(projectId)) {
            const row = await store.one(projectId, commitHash, check.id);
            if (!row || !WORD[row.status]) {
                return;
            }
            rows.push({check, row});
        }
        const holding = rows.filter(item => item.row.status === 'passed').length;
        const severity = rows.some(item => item.row.status === 'error') ? 'error' :
            holding === rows.length ? 'success' : 'warning';
        const message = 'Lean checked commit ' + commitHash.slice(1, 8) + ': ' + holding + ' of ' + rows.length +
            ' rule sets hold (' + rows.map(item => item.check.title + ' ' + WORD[item.row.status]).join(', ') +
            '). Details: ' + (options.pageUrl || '/evidence/') + '?project=' + encodeURIComponent(projectId);
        await webgme.notify(projectId, message, severity);
    }

    async function enqueue(projectId, commitHash, check) {
        const same = job => job.projectId === projectId && job.commitHash === commitHash && job.check === check;
        if (queue.some(same)) {
            return;
        }
        queue.push({projectId, commitHash, check});
        await store.setEvidence(projectId, commitHash, check.id, {
            status: 'queued', queuedAt: new Date(), inputHash: null, reused: false, error: ''
        });
        work();
    }

    async function runJob(job) {
        const {projectId, commitHash, check} = job;
        const record = fields => store.setEvidence(projectId, commitHash, check.id, fields);
        await record({status: 'checking'});
        try {
            const commit = await webgme.commit(projectId, commitHash);
            const inputHash = await webgme.inputHash(projectId, commitHash, check);
            let proof = await store.proof(inputHash);
            const reused = !!proof;
            if (!proof) {
                const run = await webgme.check(projectId, commitHash, check);
                if (run.evidence.status === 'error') {
                    throw new Error(run.evidence.error);
                }
                if (run.evidence.commitHash !== commitHash || run.evidence.inputHash !== inputHash) {
                    throw new Error('The run record is about another model version; the result was not stored.');
                }
                proof = Object.assign({_id: inputHash, artifact: run.artifact, checkId: check.id, text: check.text},
                    run.evidence);
                await store.saveProof(proof);
            }
            await record({
                status: proof.status, inputHash, reused, rootHash: commit.root, finishedAt: new Date()
            });
            log(check.id + ' ' + commitHash.slice(0, 8) + ' ' + proof.status + (reused ? ' (reused)' : ''));
        } catch (err) {
            await record({status: 'error', error: err.message, finishedAt: new Date()});
            log(check.id + ' ' + commitHash.slice(0, 8) + ' error: ' + err.message);
        }
    }

    // Every commit is checked, one at a time, in the order the commits arrived.
    function work() {
        if (working || stopped) {
            return;
        }
        working = (async () => {
            while (queue.length && !stopped) {
                const job = queue.shift();
                try {
                    await runJob(job);
                } catch (err) {
                    log('store error: ' + err.message);
                }
                if (notifying && !queue.some(next => next.projectId === job.projectId)) {
                    await notify(job.projectId, job.commitHash).catch(err => log('no notification: ' + err.message));
                }
            }
        })().finally(() => {
            working = null;
        });
    }

    // Webhooks are sent once and not repeated, so look for what was missed while not running.
    async function catchUp() {
        for (const row of await store.unfinished()) {
            const check = checks.find(item => item.id === row.checkId && item.projectId === row.projectId);
            if (check) {
                await enqueue(row.projectId, row.commitHash, check);
            }
        }
        for (const projectId of new Set(checks.map(check => check.projectId))) {
            let commits = [];
            try {
                commits = (await webgme.commits(projectId, HISTORY)).reverse();
            } catch (err) {
                log('no commits read for ' + projectId + ': ' + err.message);
            }
            for (const commit of commits) {
                for (const check of checksOf(projectId)) {
                    if (!await store.one(projectId, commit._id, check.id)) {
                        await enqueue(projectId, commit._id, check);
                    }
                }
            }
        }
    }

    const app = express();
    const handle = action => (req, res, next) => action(req, res).catch(next);
    app.disable('x-powered-by');
    app.use(express.json({limit: '1mb'}));

    app.post('/webhook', handle(async (req, res) => {
        const {event, projectId, data} = req.body || {};
        const commitHash = data && data.commitHash;
        if (event !== 'COMMIT' || typeof projectId !== 'string' || !COMMIT_HASH.test(commitHash)) {
            res.sendStatus(204);
            return;
        }
        for (const check of checksOf(projectId)) {
            await enqueue(projectId, commitHash, check);
        }
        res.sendStatus(202);
    }));

    app.get('/api/projects', (req, res) => {
        const projects = {};
        checks.forEach(check => {
            (projects[check.projectId] = projects[check.projectId] || []).push(
                {id: check.id, title: check.title, node: check.node, scope: check.scope, text: check.text});
        });
        res.json({projects: projects, webgmeUrl: options.webgmeUrl || ''});
    });

    app.get('/api/commits', handle(async (req, res) => {
        const projectId = String(req.query.project || '');
        if (!checksOf(projectId).length) {
            res.status(404).json({error: 'No checks are set up for this project.'});
            return;
        }
        const byCommit = {};
        (await store.evidence(projectId)).forEach(row => {
            (byCommit[row.commitHash] = byCommit[row.commitHash] || {})[row.checkId] = {
                status: row.status, inputHash: row.inputHash, reused: row.reused, error: row.error
            };
        });
        res.json((await webgme.commits(projectId, HISTORY)).map(commit => ({
            hash: commit._id, root: commit.root, parents: commit.parents, updater: commit.updater,
            time: commit.time, message: commit.message, evidence: byCommit[commit._id] || {}
        })));
    }));

    app.get('/api/proofs/:hash', handle(async (req, res) => {
        const proof = await store.proof(req.params.hash);
        if (!proof) {
            res.status(404).json({error: 'No such proof.'});
            return;
        }
        proof.commits = (await store.commitsWithProof(proof._id)).map(row => row.commitHash);
        res.json(proof);
    }));

    app.post('/api/check', handle(async (req, res) => {
        const {projectId, commitHash, checkId} = req.body || {};
        const check = checksOf(projectId).find(item => item.id === checkId);
        if (!check || !COMMIT_HASH.test(commitHash)) {
            res.status(400).json({error: 'Unknown project, commit or check.'});
            return;
        }
        await enqueue(projectId, commitHash, check);
        res.sendStatus(202);
    }));

    // The page names results with the same words as the editor.
    app.get('/verdicts.js', (req, res) => res.sendFile(path.join(__dirname, '../common/verdicts.js')));
    app.use(express.static(path.join(__dirname, 'public')));

    app.use((err, req, res, next) => {  // eslint-disable-line no-unused-vars
        log(req.path + ': ' + err.message);
        res.status(err.status || 502).json({error: err.message});
    });

    return {
        app,
        catchUp,
        // Resolves when nothing is queued.
        idle: async () => {
            while (working) {
                await working;
            }
        },
        stop: async () => {
            stopped = true;
            await working;
        }
    };
}

module.exports = {createService: createService};
