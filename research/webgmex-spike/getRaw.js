'use strict';
/**
 * Spike helper: runs CheckWithLean on one model of a seed (in memory, with a private copy of lean/ so the shared
 * Generated/ folder is not touched) and saves the files of its artifact (model.json, MetaMeaning.lean, ...) under
 * out/<Seed>/<model path>/.
 *
 *   node getRaw.js <Seed> <model path>
 */
const fs = require('fs');
const path = require('path');
const os = require('os');
const BLUEROV = '/home/tamas/_PROJECTS_/_NFM2027_/nfm2027-bluerov';
const SPIKE = __dirname;

const [seedName, modelPath, rulesFile] = process.argv.slice(2);
const text = rulesFile ? fs.readFileSync(rulesFile, 'utf8') : '';
const scope = (text.match(/^\s*constraintset\s+\S+\s+for\s+(\S+)/m) || [])[1] || '';
const privateDir = path.join(process.env.SPIKE_TMP || os.tmpdir(), 'spike-lean');
if (!fs.existsSync(path.join(privateDir, 'lean-toolchain'))) {
    fs.cpSync(path.join(SPIKE, '../../lean'), privateDir, {recursive: true, filter: file => !/[\\/]Generated[\\/]/.test(file)});
    fs.mkdirSync(path.join(privateDir, 'Generated'), {recursive: true});
}
// After the config is read: WebGME takes WEBGME_* variables as config keys.
const lib = require(path.join(BLUEROV, 'experiments/measurement/lib.js'));
process.env.WEBGME_LEAN_DIR = privateDir;
const AdmZip = require(path.join(BLUEROV, 'node_modules/adm-zip'));

(async () => {
    const seedFile = path.join(BLUEROV, 'src/seeds', seedName, seedName + '.webgmex');
    const ctx = await lib.openSeed(seedFile);
    const started = Date.now();
    const result = await new Promise(resolve => ctx.manager.executePlugin('CheckWithLean', {scope, text},
        {project: ctx.project, commitHash: ctx.commitHash, branchName: 'master', activeNode: modelPath, activeSelection: []},
        (err, out) => resolve(out || {error: String(err)})));
    console.error('plugin', ((Date.now() - started) / 1000).toFixed(1), 's');
    if (!result.artifacts || !result.artifacts.length) {
        console.error('no artifact', result.error, JSON.stringify(result.messages));
        process.exit(1);
    }
    const zip = new AdmZip(Buffer.from(await ctx.manager.blobClient.getObject(result.artifacts[0])));
    const out = path.join(SPIKE, 'out', seedName, modelPath.replace(/\//g, '_'));
    fs.mkdirSync(out, {recursive: true});
    zip.getEntries().forEach(entry => {
        fs.writeFileSync(path.join(out, entry.entryName.replace(/[\\/]/g, '_')), entry.getData());
    });
    console.log(out, zip.getEntries().map(e => e.entryName).join(' '));
    process.exit(0);
})().catch(err => { console.error(err); process.exit(1); });
