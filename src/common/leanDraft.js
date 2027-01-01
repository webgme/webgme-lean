/*eslint-env node*/
/**
 * Compiles a drafted constraint with Lean, without any model: the types of the metamodel, the rule, and
 * what the rule means for every model. This is what Describe and the bot's tools stand on, so that no
 * draft is offered as valid because a language model said it had compiled it.
 *
 * The types take longest. Their compiled form is kept per metamodel in .lake/build/drafts, apart from
 * the modules of CheckWithLean, so drafting does not disturb a check that is running.
 */
'use strict';

const fs = require('fs');
const path = require('path');
const leanCheck = require('./leanCheck');
const leanFix = require('./leanFix');
const leanRun = require('./leanRun');
const theories = require('./theories');

const LIBRARY = ['WebGMELean.Coverage', 'WebGMELean.Argument', 'WebGMELean.Always', 'WebGMELean.Network'];
const TIMEOUT_MS = 120000;
const building = new Map();
let drafts = 0;
// The server's limits for Lean (leanRun.settings): memory and threads per command, and commands at a time. Drafts are
// not run in the sandbox: they are compiled in .lake/build/drafts, outside the folders of CheckWithLean's runs.
let limits = leanRun.settings(null);

/** Takes the limits of the server: leanRun.settings(gmeConfig). */
function configure(given) {
    limits = given || leanRun.settings(null);
}

// `lake env lean` with the limits, in one of the server's places for Lean.
function lean(args, leanDir, timeoutMs, env) {
    return leanRun.withSlot(leanDir, limits.maxParallel, () =>
        leanRun.runCommand(['lake', 'env', 'lean'].concat(leanRun.limitArgs(limits), args), leanDir, timeoutMs, env));
}

/** Reads a draft into Lean text without running Lean. Returns leanCheck.buildProgram's result. */
function leanReader(types, scope) {
    const dsl = leanFix.generateDomainDSL({name: 'Draft', rootType: scope, nodes: types});
    const byName = {};
    dsl.typeDefinitions.forEach(type => { byName[type.name] = type; });
    let domainSource = '';
    return constraint => {
        const body = String(constraint || '').replace(/^\s*constraintset\b.*$/gm, '');
        domainSource = domainSource || leanFix.generateLeanTypes(dsl);
        return leanCheck.buildProgram({
            domainSource: domainSource, scopeType: scope, types: byName, rootId: '/', constraintsImport: 'DraftRule',
            domainImport: 'DraftDomain',
            theories: theories.forText(body),
            text: 'constraintset Draft for ' + (/^[A-Za-z_]\w*$/.test(scope) ? scope : '«' + scope + '»') + '\n' + body,
            nodes: [{id: '/', guid: '00000000-0000-0000-0000-000000000001', name: '', metaType: scope, attributes: {}, pointers: {}, sets: {}, children: []}]
        });
    };
}

const unavailable = reason => ({status: 'unavailable', errors: [], note: reason, meanings: []});
const noVerdict = reason => ({status: 'no verdict', errors: [], note: reason, meanings: []});

// The compiled types, made once per metamodel and reused by every later draft.
function compiledDomain(program, leanDir) {
    const key = leanRun.sha256(program.domainModule + fs.readFileSync(path.join(leanDir, 'lean-toolchain'), 'utf8'));
    const dir = path.join(leanDir, '.lake', 'build', 'drafts', key.slice(0, 16));
    const done = path.join(dir, 'DraftDomain.olean');
    if (!building.has(dir) || (building.get(dir).done && !fs.existsSync(done))) {
        building.set(dir, (async () => {
            const library = await leanRun.withLock(leanDir, () =>
                leanRun.runCommand(['lake', 'build'].concat(LIBRARY), leanDir, TIMEOUT_MS));
            if (library.code !== 0) {
                return {failed: library};
            }
            if (fs.existsSync(done)) {
                return {dir: dir};
            }
            fs.mkdirSync(dir, {recursive: true});
            const source = path.join(dir, 'DraftDomain.lean');
            const partial = path.join(dir, process.pid + '.olean');
            fs.writeFileSync(source, program.domainModule);
            const run = await lean(['-o', partial, source], leanDir, TIMEOUT_MS);
            if (run.code !== 0) {
                return {failed: run};
            }
            fs.renameSync(partial, done);
            return {dir: dir};
        })().then(result => {
            if (result.failed) {
                building.delete(dir);
            } else {
                building.get(dir).done = true;
            }
            return result;
        }, err => {
            building.delete(dir);
            throw err;
        }));
    }
    return building.get(dir);
}

function firstLines(run) {
    return ((run.stdout || '') + '\n' + (run.stderr || '')).split('\n').map(line => line.trim())
        .filter(Boolean).slice(0, 3).join(' ');
}

/**
 * @returns {Promise<{status: string, errors: string[], note: string, meanings: string[]}>} status:
 *   'compiled'     Lean accepts the rule; meanings are the general theorems it also proved
 *   'not valid'    the rule cannot be put into Lean, or Lean refuses it; errors say why
 *   'no verdict'   Lean did not finish
 *   'unavailable'  Lean could not be run here
 */
async function compileDraft(read, constraint, options) {
    const program = read(constraint);
    const leanDir = options && options.leanDir || leanRun.leanDirectory();
    if (!program.ok) {
        return {status: 'not valid', errors: [program.error], note: '', meanings: []};
    }
    if (!program.proved) {
        return {status: 'not valid', errors: ['No constraint was found.'], note: '', meanings: []};
    }
    if (!fs.existsSync(path.join(leanDir, 'lean-toolchain'))) {
        return unavailable('No Lean project was found.');
    }
    const domain = await compiledDomain(program, leanDir);
    if (domain.failed) {
        return domain.failed.code === null ? noVerdict('Lean did not finish reading the metamodel in time.') :
            unavailable(domain.failed.code === 127 ? 'Lean is not installed.' :
                'The metamodel did not compile: ' + firstLines(domain.failed));
    }
    drafts += 1;
    const file = path.join(domain.dir, 'rule-' + process.pid + '-' + drafts + '.lean');
    // One file: the rule, then what it means. Imports have to come first, and once.
    const body = (program.constraintsModule + '\n' + program.generalModule).split('\n')
        .filter(line => !/^import /.test(line)).join('\n');
    fs.writeFileSync(file, LIBRARY.map(name => 'import ' + name + '\n').join('') + 'import DraftDomain\n' + body);
    try {
        const run = await lean([file], leanDir, options && options.timeoutMs || TIMEOUT_MS, {LEAN_PATH: domain.dir});
        if (run.code === null) {
            return noVerdict('Lean did not finish compiling the rule in time.');
        }
        if (run.code === 127) {
            return unavailable('Lean is not installed.');
        }
        const errors = leanCheck.ruleErrors(fs.readFileSync(file, 'utf8'), run.stdout + '\n' + run.stderr, program.general);
        if (errors.length) {
            return {status: 'not valid', errors: errors, note: '', meanings: []};
        }
        // Lean may also stop without naming a line; then nothing was compiled.
        if (run.code !== 0 && !/:\d+:\d+: error(\([^)]*\))?:/.test(run.stdout + run.stderr)) {
            return noVerdict('Lean stopped: ' + firstLines(run));
        }
        return {
            status: 'compiled', errors: [], note: '',
            meanings: leanCheck.generalResults(program, run.stdout)
                .filter(item => item.status === 'proved').map(item => item.meaning)
        };
    } finally {
        fs.rmSync(file, {force: true});
    }
}

module.exports = {leanReader: leanReader, compileDraft: compileDraft, configure: configure};
