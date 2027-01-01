'use strict';

const path = require('path');
const express = require('express');
const ruleSets = require('../common/ruleSets');
const {zip} = require('./zip');

const COMMIT_HASH = /^#[0-9a-f]{40}$/;
// How many commits the page lists, and how far back missed commits are looked for.
const HISTORY = 100;
// The evidence row that sums up a commit; the others are one per checked element.
const COMMIT = '*';
const DONE = ['passed', 'failed', 'error'];

/**
 * The evidence service: it is told of each commit (enqueue), and checks every element of the model that a
 * rule set is written for, the project's own or a library's (CheckWithLean's listTargets). A result is reused when an
 * element's Lean input is unchanged. The page at / shows, per commit, how each source of rules fares: the project, each
 * library and the metamodel. See docs/evidence-store.md.
 *
 * @param {object} options
 * @param {object} options.store - from store.js
 * @param {object} options.webgme - from webgme.js
 * @param {object[]} options.projects - {projectId, branch?, constraintsOnly?: [concept keys checked without META rules]}
 * @param {string} [options.webgmeUrl] - WebGME's address for links when the page is opened directly
 * @param {boolean} [options.notify=true] - tell the editors that have the project open when a commit's evidence is
 *     ready (needs webgme.notify, WebGME's POST .../notification)
 * @param {string} [options.pageUrl='/evidence/'] - where users open the page, for the link in the message
 * @param {function} [options.userOf] - (req) => the user a request comes from; their rights apply to it
 * @param {function} [options.canRead] - async (userId, projectId) => may the user see the project; without it, everyone
 * @param {function} [options.log]
 */
function createService(options) {
    const {store, webgme} = options;
    const log = options.log || (() => {});
    const projects = options.projects || [];
    const queue = [];
    let working = null;
    let stopped = false;

    const projectOf = projectId => projects.find(project => project.projectId === projectId);
    // Checks and reads go to WebGME as a user: the one who made the commit, or who asks.
    const asUser = userId => (userId && typeof webgme.as === 'function' ? webgme.as(userId) : webgme);
    const userOf = req => (options.userOf ? options.userOf(req) : null);
    const canRead = (userId, projectId) => (options.canRead ? options.canRead(userId, projectId) : true);
    // Who reads a project's commits when nobody asked: the project's own setting, else its owner.
    const readerOf = project => project.checkAs || project.projectId.split('+')[0];
    const notifying = options.notify !== false && typeof webgme.notify === 'function';

    // `userId`: whose rights the check runs with, normally the one who made the commit.
    async function enqueue(projectId, commitHash, userId) {
        if (!projectOf(projectId) || !COMMIT_HASH.test(commitHash) ||
            queue.some(job => job.projectId === projectId && job.commitHash === commitHash)) {
            return;
        }
        userId = userId || readerOf(projectOf(projectId));
        queue.push({projectId, commitHash, userId});
        await store.setEvidence(projectId, commitHash, COMMIT, {
            status: 'queued', queuedAt: new Date(), error: '', targets: 0, sources: {}, checkedAs: userId
        });
        work();
    }

    // One element of the model: find or make the proof for its Lean input.
    async function checkTarget(webgme, projectId, commitHash, target, project) {
        const record = fields => store.setEvidence(projectId, commitHash, target.node, fields);
        const check = {
            node: target.node, branch: project.branch, scope: '', text: '',
            constraintsOnly: (project.constraintsOnly || []).includes(target.type)
        };
        await record({status: 'checking', queuedAt: new Date(), name: target.name, type: target.type, rules: target.sources,
            guid: target.guid || '', place: target.place || target.name, parent: target.parent || '',
            inputHash: null, reused: false, error: '', sources: {}});
        try {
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
                // The record first: a proof in the store always has its record there.
                await store.saveRecord(inputHash, run.files);
                proof = Object.assign({_id: inputHash, record: true}, run.evidence);
                await store.saveProof(proof);
            }
            const sources = ruleSets.bySource(proof);
            await record({status: proof.status, inputHash, reused, sources, finishedAt: new Date()});
            return {status: proof.status, sources, reused};
        } catch (err) {
            const sources = {};
            target.sources.forEach(source => {
                sources[source] = {status: 'error', broken: 0, rules: 0};
            });
            await record({status: 'error', error: err.message, sources, finishedAt: new Date()});
            return {status: 'error', sources, reused: false, error: err.message};
        }
    }

    // How each source fares over the checked elements: {source: {status, failedIn, of, broken}}.
    function summary(results) {
        const out = {};
        results.forEach(result => {
            Object.keys(result.sources).forEach(source => {
                const entry = out[source] = out[source] || {status: 'passed', failedIn: 0, of: 0, broken: 0};
                const mine = result.sources[source];
                entry.of += 1;
                entry.broken += mine.broken;
                if (mine.status === 'failed') {
                    entry.failedIn += 1;
                    entry.status = entry.status === 'error' ? 'error' : 'failed';
                } else if (mine.status === 'error') {
                    entry.status = 'error';
                }
            });
        });
        return out;
    }

    async function runJob(job) {
        const {projectId, commitHash} = job;
        const project = projectOf(projectId);
        const webgme = asUser(job.userId);
        const record = fields => store.setEvidence(projectId, commitHash, COMMIT, fields);
        await record({status: 'checking'});
        try {
            const commit = await webgme.commit(projectId, commitHash);
            const targets = await webgme.targets(projectId, commitHash, project.branch);
            await record({targets: targets.length, rootHash: commit.root});
            const results = [];
            let reused = 0;
            for (const target of targets) {
                const result = await checkTarget(webgme, projectId, commitHash, target, project);
                results.push(result);
                reused += result.reused ? 1 : 0;
            }
            const status = !targets.length ? 'error' : results.some(result => result.status === 'error') ? 'error' :
                results.some(result => result.status === 'failed') ? 'failed' : 'passed';
            await record({status, sources: summary(results), reused, finishedAt: new Date(),
                error: targets.length ? '' : 'No rule set of the project or its libraries is written for any of its elements.'});
            log(commitHash.slice(0, 8) + ' ' + status + ', ' + targets.length + ' elements, ' + reused + ' reused');
        } catch (err) {
            await record({status: 'error', error: err.message, finishedAt: new Date()});
            log(commitHash.slice(0, 8) + ' error: ' + err.message);
        }
    }

    // One short message per commit, with a link to it on the page. Sent only when nothing else of the project is
    // waiting, so catching up on many commits ends in one message.
    async function notify(projectId, commitHash, userId) {
        const row = await store.one(projectId, commitHash, COMMIT);
        if (!row || !DONE.includes(row.status)) {
            return;
        }
        const url = (options.pageUrl || '/evidence/') + '?project=' + encodeURIComponent(projectId) +
            '&commit=' + encodeURIComponent(commitHash);
        await asUser(userId).notify(projectId, 'Commit ' + commitHash.slice(1, 8) + ': evidence is ready', url);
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
                    await notify(job.projectId, job.commitHash, job.userId).catch(err => log('no notification: ' + err.message));
                }
            }
        })().finally(() => {
            working = null;
        });
    }

    // Commits made while the store was not running are looked for when it starts.
    async function catchUp() {
        for (const row of await store.unfinished()) {
            if (row.checkId === COMMIT && projectOf(row.projectId)) {
                await enqueue(row.projectId, row.commitHash, row.checkedAs);
            }
        }
        for (const project of projects) {
            let commits = [];
            try {
                commits = (await asUser(readerOf(project)).commits(project.projectId, HISTORY)).reverse();
            } catch (err) {
                log('no commits read for ' + project.projectId + ': ' + err.message);
            }
            for (const commit of commits) {
                if (!await store.one(project.projectId, commit._id, COMMIT)) {
                    await enqueue(project.projectId, commit._id, (commit.updater || [])[0]);
                }
            }
        }
    }

    const app = express();
    const handle = action => (req, res, next) => action(req, res).catch(next);
    app.disable('x-powered-by');
    // Inside WebGME the body has been read already.
    const json = express.json({limit: '1mb'});
    app.use((req, res, next) => (req.body !== undefined ? next() : json(req, res, next)));

    app.get('/api/projects', handle(async (req, res) => {
        const user = userOf(req);
        const readable = [];
        for (const project of projects) {
            if (await canRead(user, project.projectId)) {
                readable.push(project.projectId);
            }
        }
        res.json({projects: readable, webgmeUrl: options.webgmeUrl || ''});
    }));

    // A project the user may not see is answered as if it were not followed.
    const known = async (req, res, projectId) => {
        projectId = String(projectId || '');
        if (!projectOf(projectId) || !await canRead(userOf(req), projectId)) {
            res.status(404).json({error: 'The evidence service does not follow this project.'});
            return null;
        }
        return projectId;
    };

    app.get('/api/commits', handle(async (req, res) => {
        const projectId = await known(req, res, req.query.project);
        if (!projectId) {
            return;
        }
        const byCommit = {};
        (await store.evidence(projectId)).filter(row => row.checkId === COMMIT).forEach(row => {
            byCommit[row.commitHash] = {status: row.status, sources: row.sources || {}, targets: row.targets || 0,
                reused: row.reused || 0, error: row.error || ''};
        });
        res.json((await asUser(userOf(req)).commits(projectId, HISTORY)).map(commit => ({
            hash: commit._id, root: commit.root, parents: commit.parents, updater: commit.updater,
            time: commit.time, message: commit.message, evidence: byCommit[commit._id] || {status: 'none', sources: {}}
        })));
    }));

    // The checked elements of one commit.
    app.get('/api/commit', handle(async (req, res) => {
        const projectId = await known(req, res, req.query.project);
        if (!projectId) {
            return;
        }
        const commitHash = String(req.query.commit || '');
        res.json((await store.ofCommit(projectId, commitHash)).filter(row => row.checkId !== COMMIT).map(row => ({
            node: row.checkId, name: row.name, place: row.place || row.name, parent: row.parent || '', guid: row.guid || '', type: row.type, rules: row.rules || [], status: row.status,
            inputHash: row.inputHash, reused: row.reused, sources: row.sources || {}, error: row.error || ''
        })).sort((a, b) => (a.node < b.node ? -1 : a.node > b.node ? 1 : 0)));
    }));

    // A proof, and its run record, only for a user who may read a followed project that has the result.
    async function visibleProof(req, res) {
        const proof = await store.proof(String(req.params.hash));
        const rows = proof ? await store.commitsWithProof(proof._id) : [];
        let visible = false;
        for (const projectId of new Set(rows.map(row => row.projectId))) {
            visible = visible || (!!projectOf(projectId) && await canRead(userOf(req), projectId));
        }
        if (!proof || !visible) {
            res.status(404).json({error: 'No such proof.'});
            return null;
        }
        proof.commits = [...new Set(rows.map(row => row.commitHash))];
        return proof;
    }

    app.get('/api/proofs/:hash', handle(async (req, res) => {
        const proof = await visibleProof(req, res);
        if (proof) {
            res.json(proof);
        }
    }));

    // The run record as a zip: the Lean project as it ran, the claims and recheck/recheck.sh (docs/rechecking.md).
    app.get('/api/proofs/:hash/record', handle(async (req, res) => {
        const proof = await visibleProof(req, res);
        const files = proof && await store.record(proof._id);
        if (!proof) {
            return;
        }
        if (!files) {
            res.status(404).json({error: 'The store has no run record for this proof.'});
            return;
        }
        res.set('Content-Type', 'application/zip');
        res.set('Content-Disposition', 'attachment; filename="lean-check-' + proof._id.slice(0, 12) + '.zip"');
        res.send(zip(files));
    }));

    app.post('/api/check', handle(async (req, res) => {
        const {projectId, commitHash} = req.body || {};
        if (!await known(req, res, projectId)) {
            return;
        }
        if (!COMMIT_HASH.test(commitHash)) {
            res.status(400).json({error: 'Unknown commit.'});
            return;
        }
        await enqueue(projectId, commitHash, userOf(req));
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
        enqueue,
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

module.exports = {createService: createService, COMMIT: COMMIT};
