'use strict';

/**
 * leanllm router.
 *
 * Explain turns a constraint into a sentence on the server. No model is required.
 * Translate compiles every draft with Lean. It sends a description to an OpenAI-compatible /v1/chat/completions endpoint
 * (vLLM, llama.cpp, or Ollama). Settings live on the component:
 *
 *   config.rest.components.leanllm.options.llm = { backend, baseUrl, model, apiKey, checkers, request }
 *
 * checkers names the models that are asked whether a draft says what was requested (default: the model
 * itself). request holds extra fields for every chat request, such as { reasoning_effort: 'none' }.
 * LLM_BACKEND, LLM_BASE_URL, LLM_MODEL, LLM_API_KEY, and LLM_CHECKERS (comma-separated) override those fields when set.
 * That is the same set gmebot's cback router reads, so one environment can drive both later.
 */

const util = require('util');
const express = require('express');
const nl = require('./nl-bundle');
const leanCheck = require('../../common/leanCheck');
const leanDraft = require('../../common/leanDraft');
const leanRun = require('../../common/leanRun');
const metaLanguage = require('../../common/metaLanguage');
const constraintCheck = require('../../common/constraintCheck');

const router = express.Router();
const DEFAULT_BASE_URL = 'http://127.0.0.1:8000/v1';
const DEFAULT_TIMEOUT_MS = 120000;

function trim(value) {
    if (value === undefined || value === null) {
        return '';
    }
    return String(value).trim();
}

function resolveLlm(gmeConfig) {
    const component = gmeConfig && gmeConfig.rest && gmeConfig.rest.components &&
        gmeConfig.rest.components.leanllm;
    const llm = (component && component.options && component.options.llm) || {};
    const backendRaw = (trim(process.env.LLM_BACKEND) || trim(llm.backend) || 'openai').toLowerCase();
    const backend = backendRaw === 'anthropic' ? 'anthropic' : 'openai';
    const baseUrl = trim(process.env.LLM_BASE_URL) || trim(llm.baseUrl) || DEFAULT_BASE_URL;
    const model = trim(process.env.LLM_MODEL) || trim(llm.model);
    const apiKey = trim(process.env.LLM_API_KEY) || trim(llm.apiKey);
    // Models asked whether a draft says what was requested. Other models than the author notice more.
    const named = trim(process.env.LLM_CHECKERS).split(',').map(trim).filter(Boolean);
    const checkers = named.length ? named : Array.isArray(llm.checkers) && llm.checkers.length ? llm.checkers : [model];
    const configured = backend === 'openai' && baseUrl !== '' && model !== '';
    const timeoutMs = Number(llm.timeoutMs) > 0 ? Number(llm.timeoutMs) : DEFAULT_TIMEOUT_MS;

    return { backend, baseUrl, model, apiKey, checkers, request: llm.request || {}, configured, timeoutMs };
}

function publicLlm(settings) {
    return {
        backend: settings.backend,
        model: settings.model,
        baseUrl: settings.baseUrl,
        configured: settings.configured
    };
}

const STATUS_TIMEOUT_MS = 2500;

function modelIds(payload) {
    var data = payload && (payload.data || payload.models);
    var ids = [];
    if (!Array.isArray(data)) {
        return null;
    }
    data.forEach(function (item) {
        if (!item) {
            return;
        }
        if (typeof item === 'string') {
            ids.push(item);
        } else if (item.id || item.name) {
            ids.push(item.id || item.name);
        }
    });
    return ids;
}

async function modelStatus(settings) {
    var url;
    var headers;
    var controller;
    var timer;
    var response;
    var text;
    var payload;
    var ids;

    if (settings.backend !== 'openai') {
        return {
            ok: false,
            reason: 'Describe needs an OpenAI-compatible endpoint. Set llm.backend to openai.'
        };
    }
    if (!settings.model) {
        return {
            ok: false,
            reason: 'Set llm.model in the leanllm component config.'
        };
    }
    if (!settings.baseUrl) {
        return {
            ok: false,
            reason: 'Set llm.baseUrl in the leanllm component config.'
        };
    }

    url = settings.baseUrl.replace(/\/$/, '') + '/models';
    headers = {};
    if (settings.apiKey) {
        headers.Authorization = 'Bearer ' + settings.apiKey;
    }
    controller = new AbortController();
    timer = setTimeout(function () { controller.abort(); }, STATUS_TIMEOUT_MS);
    try {
        response = await fetch(url, { method: 'GET', headers: headers, signal: controller.signal });
        text = await response.text();
        if (!response.ok) {
            return {
                ok: false,
                reason: 'The model server returned ' + response.status + '.'
            };
        }
        try {
            payload = JSON.parse(text);
        } catch (err) {
            return {
                ok: false,
                reason: 'The model server did not return a model list.'
            };
        }
        ids = modelIds(payload);
        if (!ids || ids.length === 0) {
            return {
                ok: false,
                reason: 'The model server is up, but it is not serving a model.'
            };
        }
        if (ids.indexOf(settings.model) === -1) {
            return {
                ok: false,
                reason: 'The model server is up, but it is not serving "' + settings.model + '".'
            };
        }
        return { ok: true, reason: '' };
    } catch (err) {
        if (err && err.name === 'AbortError') {
            return { ok: false, reason: 'The model server did not respond.' };
        }
        return {
            ok: false,
            reason: 'The model server at ' + settings.baseUrl + ' is not reachable.'
        };
    } finally {
        clearTimeout(timer);
    }
}

async function chatComplete(settings, prompt, systemPrompt) {
    const url = settings.baseUrl.replace(/\/$/, '') + '/chat/completions';
    const headers = { 'Content-Type': 'application/json' };
    if (settings.apiKey) {
        headers.Authorization = 'Bearer ' + settings.apiKey;
    }
    const controller = new AbortController();
    const timer = setTimeout(function () { controller.abort(); }, settings.timeoutMs);
    try {
        const response = await fetch(url, {
            method: 'POST',
            headers: headers,
            body: JSON.stringify(Object.assign({}, settings.request, {
                model: settings.model,
                temperature: 0,
                messages: [
                    { role: 'system', content: systemPrompt || 'You translate constraints.' },
                    { role: 'user', content: prompt }
                ]
            })),
            signal: controller.signal
        });
        const text = await response.text();
        if (!response.ok) {
            throw new Error('LLM request failed (' + response.status + '): ' + text.slice(0, 300));
        }
        const json = JSON.parse(text);
        const content = json.choices && json.choices[0] && json.choices[0].message &&
            json.choices[0].message.content;
        if (!content) {
            throw new Error('LLM response had no message content');
        }
        return content;
    } catch (err) {
        if (err && err.name === 'AbortError') {
            throw new Error('LLM request timed out after ' + (settings.timeoutMs / 1000) + 's');
        }
        throw err;
    } finally {
        clearTimeout(timer);
    }
}

// The concept that the constraint set in the editor is for, when it names one.
function scopeOf(existing, types, rootType) {
    const named = /^\s*constraintset\s+\S+\s+for\s+(?:«([^»\n]*)»|(\S+))/m.exec(existing || '');
    const name = named && (named[1] || named[2]);
    return types.some(function (type) { return type && type.name === name; }) ? name : rootType;
}

/**
 * Asks every checker whether the rule says what was asked for. One at a time: a local server may have room
 * for one model only. A checker that fails has no opinion; the others still count.
 */
async function crossCheck(settings, request) {
    const answers = [];
    for (const model of settings.checkers) {
        try {
            const answer = await nl.crossCheckText(Object.assign({}, request, {
                complete: function (prompt) {
                    return chatComplete(Object.assign({}, settings, { model: model }), prompt, 'You check formal rules.');
                }
            }));
            answers.push(Object.assign({ model: model }, answer));
        } catch (err) {
            answers.push({ model: model, doubt: null, reason: err.message || String(err) });
        }
    }
    return answers;
}

/** Compiles drafts about one concept. The same text is compiled once. */
function compilerFor(types, scope) {
    const known = types.some(function (type) { return type && type.name === scope; });
    const read = known && leanDraft.leanReader(types, scope);
    const reports = new Map();
    return function (constraint) {
        if (!known) {
            return Promise.resolve({
                status: 'unavailable', errors: [], meanings: [],
                note: 'Not compiled: choose a scope concept first, so that Lean knows what the rule is about.'
            });
        }
        if (!reports.has(constraint)) {
            reports.set(constraint, leanDraft.compileDraft(read, constraint));
        }
        return reports.get(constraint);
    };
}

const domains = new Map();      // the last few metamodels that were read, by project, model version and scope

async function projectDomain(middlewareOpts, logger, projectId, branch, wanted, userId) {
    const Core = global.requireJS('common/core/coreQ');
    const project = await middlewareOpts.safeStorage.openProject({ projectId: projectId, username: userId });
    const commitHash = await project.getBranchHash(branch);
    if (!commitHash) {
        throw new Error('There is no branch ' + branch + '.');
    }
    const commit = await util.promisify(project.loadObject.bind(project))(commitHash);
    const key = [projectId, commit.root, wanted].join(' ');
    if (!domains.has(key)) {
        const core = new Core(project, { globConf: middlewareOpts.gmeConfig, logger: logger.fork('core') });
        const root = await core.loadRoot(commit.root);
        const types = leanCheck.metamodelNodes(metaLanguage.buildLanguage(core, root));
        const stored = constraintCheck.readStored(core.getRegistry(root, 'constraints'));
        const metaRoot = core.getMetaType(root);
        const scope = types.some(function (type) { return type.name === wanted; }) ? wanted : scopeOf(stored.text, types, stored.scope === constraintCheck.DEFAULT_SCOPE && metaRoot ?
            String(core.getAttribute(metaRoot, 'name')) : stored.scope);
        if (domains.size >= 8) {
            domains.delete(domains.keys().next().value);
        }
        domains.set(key, { types: types, scope: scope, text: stored.text, compile: compilerFor(types, scope) });
    }
    return domains.get(key);
}

/**
 * The concepts a rule about the scope can speak of: what can occur inside it at any depth, and what those
 * inherit from. The whole of a large metamodel does not fit in a language model's input.
 */
function typesInScope(types, scope) {
    const byName = new Map(types.map(function (type) { return [type.name, type]; }));
    const ancestors = new Map(types.map(function (type) {
        const found = new Set();
        (function add(name) {
            const current = byName.get(name);
            if (current && !found.has(name)) {
                found.add(name);
                add(current.baseType);
                (current.mixins || []).forEach(add);
            }
        }(type.name));
        return [type.name, found];
    }));
    if (!byName.has(scope)) {
        return types;
    }
    const inside = new Set([scope]);
    for (const name of inside) {        // grows while it is walked
        const allowed = new Set();
        ancestors.get(name).forEach(function (owner) {
            (byName.get(owner).containments || []).forEach(function (child) { allowed.add(child.childType); });
        });
        types.forEach(function (type) {
            if (Array.from(ancestors.get(type.name)).some(function (kind) { return allowed.has(kind); })) {
                inside.add(type.name);
            }
        });
    }
    const wanted = new Set();
    inside.forEach(function (name) { ancestors.get(name).forEach(function (kind) { wanted.add(kind); }); });
    return types.filter(function (type) { return wanted.has(type.name); });
}

/**
 * The metamodel a request is about. With projectId the server reads it from the project: a large one does not
 * fit in a request. Otherwise the request carries it as types.
 */
async function requestDomain(middlewareOpts, logger, req) {
    const body = req.body || {};
    const existing = typeof body.existing === 'string' ? body.existing : '';
    const rootType = typeof body.rootType === 'string' ? body.rootType : '';
    if (typeof body.projectId === 'string' && body.projectId) {
        const named = /^\s*constraintset\s+\S+\s+for\s+(?:«([^»\n]*)»|(\S+))/m.exec(existing);
        const scope = named && (named[1] || named[2]);
        return projectDomain(middlewareOpts, logger, body.projectId, String(body.branch || 'master'),
            scope && scope !== constraintCheck.DEFAULT_SCOPE ? scope : rootType, middlewareOpts.getUserId(req));
    }
    const types = Array.isArray(body.types) ? body.types : [];
    const scope = scopeOf(existing, types, rootType);
    return { types: types, scope: scope, compile: compilerFor(types, scope) };
}

function initialize(middlewareOpts) {
    const logger = middlewareOpts.logger.fork('leanllm');
    const ensureAuthenticated = middlewareOpts.ensureAuthenticated;
    const settings = resolveLlm(middlewareOpts.gmeConfig);
    leanDraft.configure(leanRun.settings(middlewareOpts.gmeConfig));

    logger.info('leanllm: backend=' + settings.backend +
        ' baseUrl=' + settings.baseUrl +
        ' model=' + (settings.model || '(unset)') +
        ' translate=' + settings.configured);

    router.use(function (_req, res, next) {
        res.setHeader('X-WebGME-Media-Type', 'webgme.v1');
        next();
    });
    if (typeof ensureAuthenticated === 'function') {
        router.use(ensureAuthenticated);
    }

    router.get('/config', function (_req, res) {
        const current = resolveLlm(middlewareOpts.gmeConfig);
        res.json({
            llm: publicLlm(current),
            explain: true,
            translate: current.configured
        });
    });

    router.get('/status', async function (_req, res) {
        try {
            const current = resolveLlm(middlewareOpts.gmeConfig);
            const status = await modelStatus(current);
            res.json(status);
        } catch (err) {
            logger.error('status failed', err);
            res.status(500).json({ ok: false, reason: err.message || 'The model check failed.' });
        }
    });

    router.post('/explain', async function (req, res) {
        const constraint = req.body && req.body.constraint;
        if (!constraint || typeof constraint !== 'string') {
            res.status(400).json({ error: 'Missing constraint text' });
            return;
        }
        try {
            const result = await nl.explainText(constraint);
            res.status(result && result.success ? 200 : 422).json(result);
        } catch (err) {
            logger.error('explain failed', err);
            res.status(500).json({ error: err.message || String(err) });
        }
    });

    router.post('/translate', async function (req, res) {
        const current = resolveLlm(middlewareOpts.gmeConfig);
        const description = req.body && req.body.description;
        if (!description || typeof description !== 'string') {
            res.status(400).json({ error: 'Missing description' });
            return;
        }
        if (!current.configured) {
            res.status(503).json({
                error: 'No model is configured. Set config.rest.components.leanllm.options.llm.model and baseUrl to an OpenAI-compatible /v1 endpoint (vLLM, llama.cpp, or Ollama).'
            });
            return;
        }
        try {
            const existing = typeof req.body.existing === 'string' ? req.body.existing : '';
            const domain = await requestDomain(middlewareOpts, logger, req);
            const compile = domain.compile;
            const result = await nl.translateText({
                description: description,
                existing: existing,
                rootType: domain.scope,
                types: typesInScope(domain.types, domain.scope),
                check: function (constraint) {
                    return compile(constraint).then(function (report) { return report.errors; });
                },
                complete: function (prompt, systemPrompt) {
                    return chatComplete(current, prompt, systemPrompt);
                }
            });
            if (result && result.success) {
                const report = await compile(result.constraint);
                result.compiled = report.status === 'compiled';
                result.compileNote = report.note;
                result.meanings = report.meanings;
            }
            res.status(result && result.success ? 200 : 422).json(result);
        } catch (err) {
            logger.error('translate failed', err);
            res.status(500).json({ error: err.message || String(err) });
        }
    });

    // Asked after a draft is shown, so that nobody waits for the second opinion to see the first.
    router.post('/crosscheck', async function (req, res) {
        const current = resolveLlm(middlewareOpts.gmeConfig);
        const body = req.body || {};
        if (typeof body.description !== 'string' || typeof body.constraint !== 'string') {
            res.status(400).json({ error: 'Missing description or constraint' });
            return;
        }
        if (!current.configured) {
            res.status(503).json({ error: 'No model is configured.' });
            return;
        }
        try {
            const notes = nl.domainNotes(body.existing);
            const domain = await requestDomain(middlewareOpts, logger, req);
            res.json({
                notes: notes,
                checks: await crossCheck(current, {
                    description: body.description, constraint: body.constraint, notes: notes, types: domain.types
                })
            });
        } catch (err) {
            logger.error('crosscheck failed', err);
            res.status(500).json({ error: err.message || String(err) });
        }
    });

    /**
     * The bot's tools for one project, as MCP over HTTP. The metamodel, the scope and the constraints come
     * from the project itself, so the bot cannot be wrong about them. The tools read; they save nothing.
     */
    router.post('/mcp/:projectId', async function (req, res, next) {
        try {
            const project = await projectDomain(middlewareOpts, logger, req.params.projectId,
                String(req.query.branch || 'master'), String(req.query.scope || ''), middlewareOpts.getUserId(req));
            const current = resolveLlm(middlewareOpts.gmeConfig);
            const handler = nl.createMCPHandler({
                metamodel: { name: 'Draft', rootType: project.scope, nodes: typesInScope(project.types, project.scope) },
                rootType: project.scope,
                existingConstraints: project.text,
                compile: project.compile,
                crossCheck: current.configured ? function (description, constraint) {
                    return crossCheck(current, {
                        description: description, constraint: constraint, types: project.types,
                        notes: nl.domainNotes(project.text)
                    });
                } : undefined,
                llmProvider: current.configured ? {
                    complete: function (prompt, systemPrompt) { return chatComplete(current, prompt, systemPrompt); }
                } : undefined
            });
            await handler.expressMiddleware()(req, res, next);
        } catch (err) {
            logger.error('mcp failed: ' + (err && err.message));
            res.status(/[Nn]ot authorized|not exist|no branch/i.test(err && err.message) ? 404 : 500).json({
                jsonrpc: '2.0', id: req.body && req.body.id || null,
                error: { code: -32603, message: (err && err.message) || 'The project could not be read.' }
            });
        }
    });

    router.use(function (err, _req, res, _next) {
        logger.error('leanllm request failed: ' + (err && err.message));
        if (!res.headersSent) {
            res.status(500).json({ error: (err && err.message) || 'leanllm request failed' });
        }
    });
}

function start(callback) {
    callback();
}

function stop(callback) {
    callback();
}

module.exports = {
    initialize: initialize,
    router: router,
    start: start,
    stop: stop,
    resolveLlm: resolveLlm,
    leanReader: leanDraft.leanReader,
    compilerFor: compilerFor,
    typesInScope: typesInScope,
    scopeOf: scopeOf
};
