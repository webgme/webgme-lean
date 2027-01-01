'use strict';
/**
 * Spike helper: runs CheckWithLean on one model of a seed file, in memory, and saves the files of its run record
 * (model.json, MetaMeaning.lean, ...) under out/<Seed>/<model path>/. Run from the repository's root.
 *
 *   node research/webgmex-spike/getRaw.js <file.webgmex> <model path> [rules file]
 */
const fs = require('fs');
const path = require('path');
const AdmZip = require('adm-zip');
const testFixture = require('../../test/globals');
const leanRun = require('../../src/common/leanRun');

const SPIKE = __dirname;
const [seedFile, modelPath, rulesFile] = process.argv.slice(2);
const text = rulesFile ? fs.readFileSync(rulesFile, 'utf8') : '';
const scope = (text.match(/^\s*constraintset\s+\S+\s+for\s+(\S+)/m) || [])[1] || '';
const seedName = path.basename(seedFile, '.webgmex');

(async () => {
    const gmeConfig = testFixture.getGmeConfig();
    const WebGME = testFixture.WebGME;
    const storageUtils = WebGME.requirejs('common/storage/util');
    const Auth = require('webgme-engine/src/server/middleware/auth/memorygmeauth');
    const Memory = require('webgme-engine/src/server/storage/memory');
    const Storage = require('webgme-engine/src/server/storage/safestorage');
    const PluginCliManager = require('webgme-engine/src/plugin/climanager');
    const quiet = () => {};
    const logger = {debug: quiet, info: quiet, log: quiet, warn: quiet, error: console.error};
    logger.fork = () => logger;
    logger.forkWithOptions = logger.fork;

    const auth = new Auth(null, gmeConfig);
    await auth.connect();
    const storage = new Storage(new Memory(logger, gmeConfig), logger, gmeConfig, auth);
    await storage.openDatabase();
    const project = await storage.createProject({projectName: seedName, username: gmeConfig.authentication.guestAccount});
    project.setUser(gmeConfig.authentication.guestAccount);
    const json = JSON.parse(new AdmZip(seedFile).readAsText('project.json'));
    const {hash} = await storageUtils.insertProjectJson(project, json, {commitMessage: 'seed'});

    const manager = new PluginCliManager(project, logger, gmeConfig);
    const started = Date.now();
    const result = await new Promise(resolve => manager.executePlugin('CheckWithLean', {scope, text, recordFolder: true},
        {project, commitHash: hash, branchName: 'master', activeNode: modelPath, activeSelection: []},
        (err, out) => resolve(out || {error: String(err)})));
    console.error('plugin', ((Date.now() - started) / 1000).toFixed(1), 's');
    const named = (result.messages || []).map(message => /^Run record for the evidence store: (\S+)$/.exec(message.message))
        .filter(Boolean)[0];
    if (!named) {
        console.error('no run record', result.error, JSON.stringify(result.messages));
        process.exit(1);
    }
    const files = leanRun.takeRecord(leanRun.leanDirectory(), named[1]);
    const out = path.join(SPIKE, 'out', seedName, modelPath.replace(/\//g, '_'));
    fs.mkdirSync(out, {recursive: true});
    Object.keys(files).forEach(name => fs.writeFileSync(path.join(out, name.replace(/[\\/]/g, '_')), files[name]));
    console.log(out, Object.keys(files).join(' '));
    process.exit(0);
})().catch(err => { console.error(err); process.exit(1); });
