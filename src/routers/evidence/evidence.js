'use strict';

/**
 * The evidence store, inside the WebGME server: every commit of a followed project is checked with CheckWithLean, and
 * the verdicts and proofs are kept per commit, with a page at /evidence. See docs/evidence-store.md.
 *
 *   config.rest.components.evidence = {src, mount: 'evidence', options: {
 *       projects: [{projectId, branch?, constraintsOnly?, checkAs?}],
 *       mongoUri?,     // where to keep the results; default: WebGME's MongoDB server, database <its name>_evidence;
 *                      // 'memory' keeps them until the server stops
 *       notify?        // tell the editors when a commit's evidence is ready (default true)
 *   }}
 *
 * Users: the router hears commits from WebGME's storage, so nothing outside the server can announce one. A commit is
 * checked with the rights of the user who made it, through a token WebGME makes for that user; no password is stored.
 * Commits found when the server starts are checked as their author too, and listed as `checkAs` (default: the
 * project's owner). The page and its API show a project only to users who may read it in WebGME.
 */

const express = require('express');
const {createClient} = require('../../evidence/webgme');
const {createService} = require('../../evidence/service');
const {openStore} = require('../../evidence/store');
const leanRun = require('../../common/leanRun');

// A new one for every server (initialize): a second server in the same process must not run the first one's handlers.
let router = express.Router();
const COMMIT_EVENT = 'COMMIT';  // webgme-engine's storage CONSTANTS.COMMIT
const PROJECT = 'PROJECT';      // the authorizer's ENTITY_TYPES.PROJECT

let opts = null;
let service = null;
let starting = null;
let store = null;
let onCommit = null;
let logger = null;

// The results go next to WebGME's own data, in a database of their own.
function storeUri(gmeConfig, options) {
    if (options.mongoUri) {
        return options.mongoUri;
    }
    const uri = new URL(gmeConfig.mongo.uri);
    uri.pathname = '/' + (uri.pathname.replace(/^\//, '') || 'webgme') + '_evidence';
    return uri.toString();
}

function initialize(middlewareOpts) {
    router = module.exports.router = express.Router();
    opts = middlewareOpts;
    logger = middlewareOpts.logger.fork('evidence');
    router.use(middlewareOpts.ensureAuthenticated);
    router.use(function (req, res, next) {
        // The page uses relative addresses, so it has to be opened with the closing slash.
        if (req.method === 'GET' && req.originalUrl.split('?')[0] === req.baseUrl) {
            res.redirect(req.baseUrl.split('/').pop() + '/' + req.originalUrl.slice(req.baseUrl.length));
            return;
        }
        if (!service) {
            res.status(503).type('text').send('The evidence store is not running: ' +
                (starting ? 'it is starting.' : 'see the server log.'));
            return;
        }
        service.app(req, res, next);
    });
}

function start(callback) {
    const gmeConfig = opts.gmeConfig;
    const options = gmeConfig.rest.components.evidence.options || {};
    const gmeAuth = opts.gmeAuth;
    const login = gmeConfig.authentication.enable;
    const log = line => logger.info(line);

    // Calls to WebGME on a user's behalf. With login off, WebGME takes every call as the guest.
    const headersFor = login ? async userId => ({
        Authorization: 'Bearer ' + await gmeAuth.generateJWTokenForAuthenticatedUser(userId)
    }) : null;
    async function canRead(userId, projectId) {
        if (!login) {
            return true;
        }
        try {
            const rights = await gmeAuth.authorizer.getAccessRights(userId, projectId, {entityType: PROJECT});
            return !!(rights && rights.read);
        } catch (err) {
            return false;
        }
    }

    starting = openStore(storeUri(gmeConfig, options)).then(opened => {
        store = opened;
        service = createService({
            store: store,
            // Checks run in WebGME's worker processes, on this machine, in the same Lean folder as found from here.
            webgme: createClient('http://127.0.0.1:' + gmeConfig.server.port, headersFor, null,
                name => leanRun.takeRecord(leanRun.leanDirectory(), name)),
            projects: options.projects || [],
            notify: options.notify,
            pageUrl: (gmeConfig.client.mountedPath || '') + '/' + gmeConfig.rest.components.evidence.mount + '/',
            userOf: req => opts.getUserId(req),
            canRead: canRead,
            log: log
        });
        onCommit = (_storage, data) => {
            service.enqueue(data.projectId, data.commitHash, data.userId)
                .catch(err => logger.error('commit not queued: ' + err.message));
        };
        opts.safeStorage.addEventListener(COMMIT_EVENT, onCommit);
        // Look for missed commits once the server answers its own calls.
        const waitForServer = setInterval(() => {
            const server = opts.server;
            if (server && (typeof server.isRunning === 'function' ? server.isRunning() : server.__isRunning)) {
                clearInterval(waitForServer);
                service.catchUp().catch(err => logger.error('catch-up failed: ' + err.message));
            }
        }, 200);
        if (waitForServer.unref) {
            waitForServer.unref();
        }
        log('evidence store started, following ' + (options.projects || []).length + ' project(s)' +
            (store.memory ? ', results kept in memory' : ''));
    }).catch(err => {
        logger.error('The evidence store did not start: ' + err.message);
    }).finally(() => {
        starting = null;
    });
    // The server does not wait for the store: WebGME works without it.
    callback();
}

function stop(callback) {
    (async () => {
        await starting;
        if (onCommit) {
            opts.safeStorage.removeEventListener(COMMIT_EVENT, onCommit);
            onCommit = null;
        }
        if (service) {
            // A Lean run under way is not waited for to the end; its commit is queued again on the next start.
            await Promise.race([service.stop(), new Promise(resolve => setTimeout(resolve, 2000).unref())]);
            service = null;
        }
        if (store) {
            await store.close();
            store = null;
        }
    })().then(() => callback(), err => callback(err));
}

module.exports = {
    initialize: initialize,
    router: router,
    start: start,
    stop: stop
};
