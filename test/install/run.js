'use strict';

/**
 * Does the npm package work when somebody installs it? Run before every release and on every push.
 *
 *   node test/install/run.js [package]
 *
 * `package` is what `npm install` gets: a .tgz file or webgme-lean@<version>. Without it, this folder is packed.
 * The package is installed into new folders, as a plain WebGME server and as a webgme-cli studio, set up with the text of
 * docs/packaging.md. In each, rules are checked through the server's API, two checks at a time, and compared with
 * expected.json, and the ConstraintManager tab is opened in a browser.
 *
 *   MONGO_URL=mongodb://127.0.0.1:27017   also try the plain server with login turned on
 *   TEST_WEBGME_VERSION=latest            WebGME of the plain server (default: the oldest we support). Not WEBGME_...:
 *                                         a webgme-cli studio reads every such variable as a setting and refuses unknown ones
 *   BROWSER_CHANNEL=chrome                use the installed Chrome instead of Playwright's own browser
 *   KEEP=1                                keep the folders
 */
const assert = require('assert');
const fs = require('fs');
const net = require('net');
const os = require('os');
const path = require('path');
const {spawn, execFileSync} = require('child_process');
const {chromium} = require('playwright');
const verdicts = require('../../src/common/verdicts');

const ROOT = path.join(__dirname, '../..');
const CLI = 'webgme-cli@2.8.5';
const USER = 'tester';
const PASSWORD = 'install-test';
const work = fs.mkdtempSync(path.join(os.tmpdir(), 'webgme-lean-install-'));
const expected = JSON.parse(fs.readFileSync(path.join(__dirname, 'expected.json'), 'utf8'));
const guide = fs.readFileSync(path.join(ROOT, 'docs/packaging.md'), 'utf8');

// No language model.
const env = Object.assign({}, process.env, {NODE_ENV: 'test', LLM_BASE_URL: 'http://127.0.0.1:9/v1'});

const log = text => console.log(text);
const wait = ms => new Promise(resolve => setTimeout(resolve, ms));

function run(cwd, command, args) {
    try {
        return execFileSync(command, args, {cwd, env: Object.assign({}, env, {NODE_ENV: ''}), encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe']});
    } catch (err) {
        throw new Error(command + ' ' + args.join(' ') + ' failed:\n' + err.stdout + err.stderr);
    }
}

/** The code of one language under one heading of the guide. */
function fromGuide(heading, language) {
    const section = guide.split('\n## ').find(text => text.startsWith(heading));
    const code = section && section.match(new RegExp('```' + language + '\\n([\\s\\S]*?)```'));
    assert(code, 'docs/packaging.md has no ' + language + ' code under "' + heading + '"');
    return code[1];
}

const freePort = () => new Promise(resolve => {
    const server = net.createServer().listen(0, '127.0.0.1', () => {
        const {port} = server.address();
        server.close(() => resolve(port));
    });
});

// What only the test needs: a port of its own, and where projects and users are kept.
function testConfig(folder, port, login) {
    const storage = login ? `
config.mongo.uri = ${JSON.stringify(process.env.MONGO_URL.replace(/\/$/, '') + '/' + path.basename(work).toLowerCase())};
config.authentication.enable = true;
config.authentication.allowGuests = false;` : `
config.storage.database.type = 'memory';
config.authentication.gmeAuth.path = path.join(path.dirname(require.resolve('webgme-engine/package.json')),
    'src/server/middleware/auth/memorygmeauth.js');`;
    fs.writeFileSync(path.join(folder, 'config/config.test.js'), `'use strict';
const path = require('path'), config = require('./config.default');
config.server.port = ${port};${storage}
require('webgme/config/validator')(config);
module.exports = config;
`);
}

function plainServer(spec) {
    const folder = path.join(work, 'plain');
    const oldest = require(path.join(ROOT, 'package.json')).peerDependencies.webgme.replace(/^\D*/, '');
    fs.mkdirSync(path.join(folder, 'config'), {recursive: true});
    fs.writeFileSync(path.join(folder, 'package.json'), '{"name": "plain-server", "version": "1.0.0", "private": true}\n');
    run(folder, 'npm', ['install', '--no-audit', '--no-fund', 'webgme@' + (process.env.TEST_WEBGME_VERSION || oldest), spec]);
    fs.writeFileSync(path.join(folder, 'config/config.default.js'), fromGuide('A plain WebGME server', 'js') + '\nmodule.exports = config;\n');
    fs.writeFileSync(path.join(folder, 'config/index.js'), 'module.exports = require(\'./config.\' + (process.env.NODE_ENV || \'default\'));\n');
    fs.writeFileSync(path.join(folder, 'app.js'), `const config = require('./config'), webgme = require('webgme');
webgme.addToRequireJsPaths(config);
new webgme.standaloneServer(config).start(err => { if (err) { console.error(err); process.exit(1); } });
`);
    return folder;
}

function studio(spec) {
    const folder = path.join(work, 'studio');
    fs.mkdirSync(folder);
    run(folder, 'npx', ['--yes', CLI, 'init']);
    const commands = fromGuide('A studio made with webgme-cli', 'bash').split('\n').map(line => line.replace(/#.*/, '').trim()).filter(Boolean);
    commands.forEach(line => {
        const words = line.split(/\s+/);
        if (words[0] === 'webgme') {
            run(folder, 'npx', ['--yes', CLI].concat(words.slice(1)));
        } else {
            assert.equal(line, 'npm install webgme-lean');
            run(folder, 'npm', ['install', '--no-audit', '--no-fund', spec]);
        }
    });
    const file = path.join(folder, 'config/config.default.js');
    const text = fs.readFileSync(file, 'utf8');
    assert(text.includes('validateConfig(config);'));
    fs.writeFileSync(file, text.replace('validateConfig(config);', fromGuide('A studio made with webgme-cli', 'js') + '\nvalidateConfig(config);'));
    return folder;
}

const version = (folder, name) => JSON.parse(fs.readFileSync(path.join(folder, 'node_modules', name, 'package.json'), 'utf8')).version;

async function start(folder, port) {
    const output = fs.openSync(path.join(folder, 'output.log'), 'w');
    const server = spawn('node', ['app.js'], {cwd: folder, env, stdio: ['ignore', output, output]});
    for (let i = 0; i < 120; i += 1) {
        if (server.exitCode !== null) {
            break;
        }
        if (await fetch('http://127.0.0.1:' + port + '/api/').then(() => true, () => false)) {
            return server;
        }
        await wait(500);
    }
    server.kill();
    throw new Error('The server did not start:\n' + fs.readFileSync(path.join(folder, 'output.log'), 'utf8').slice(-3000));
}

async function checkRules(base, headers, owner, project, name, item) {
    const send = {method: 'POST', headers: Object.assign({'Content-Type': 'application/json'}, headers)};
    const body = {projectId: owner + '+' + project, branchName: 'master', activeNode: item.node, activeSelection: [], namespace: '',
        pluginConfig: {scope: item.scope, text: item.text.join('\n'), resultsMessage: true}};
    const started = await fetch(base + '/api/plugins/CheckWithLean/execute', Object.assign({body: JSON.stringify(body)}, send));
    assert.equal(started.status, 200, name + ': the check did not start: ' + started.status);
    const {resultId} = await started.json();
    let answer;
    do {
        await wait(500);
        answer = await (await fetch(base + '/api/plugins/CheckWithLean/results/' + resultId, {headers})).json();
    } while (answer.status === 'RUNNING');
    const result = answer.result || {};
    // The results per rule come as one message, as the ConstraintManager gets them; nothing goes to the blob storage.
    const results = verdicts.readResultsMessage(result.messages).results;
    assert(results, name + ': no result: ' + JSON.stringify(result.error || result.messages || answer));
    assert.deepEqual(result.artifacts || [], [], name + ': the check wrote to the blob storage');
    const found = {};
    results.constraints.forEach(rule => {
        found[rule.name] = {label: rule.label, proved: rule.proved, brokenBy: rule.brokenBy.map(element => element.id)};
    });
    assert.deepEqual(found, item.rules, name + ': other results than expected, found ' + JSON.stringify(found, null, 1));
}

async function openTab(base, token, owner, project, node, scope) {
    const browser = await chromium.launch(process.env.BROWSER_CHANNEL ? {channel: process.env.BROWSER_CHANNEL} : {});
    try {
        const context = await browser.newContext({viewport: {width: 1500, height: 950}});
        if (token) {
            await context.addCookies([{name: 'access_token', value: token, url: base}]);
        }
        const page = await context.newPage();
        const failed = [];
        page.on('response', response => { if (response.status() >= 400) { failed.push(response.status() + ' ' + response.url()); } });
        page.on('pageerror', err => failed.push(err.message));
        await page.goto(base + '/?project=' + encodeURIComponent(owner + '+' + project) + '&branch=master&node=' +
            encodeURIComponent(node) + '&visualizer=LeanEditor');
        await page.waitForSelector('.lean-editor-monaco .monaco-editor .view-line', {timeout: 60000});
        assert.match(await page.textContent('.lean-editor-monaco .view-lines'), /constraintset/);
        // Check a model from the ConstraintManager: the verdicts per rule come in the plugin's answer, and there is no
        // run record to download, since the server keeps none in its blob storage.
        // The concept the rules are about, in place of ROOT.
        await page.click('a.lean-quiet-btn.dropdown-toggle');
        await page.locator('.dropdown-menu a').filter({hasText: new RegExp('^\\s*' + scope + '\\s*$')}).first().click();
        await page.click('a.lean-quiet-btn:has(.glyphicon-play)');
        const choose = await page.waitForSelector('.modal select.form-control', {timeout: 30000}).catch(() => null);
        if (choose) {
            await choose.selectOption({index: 1});
            await page.click('.modal button:has-text("Run Lean")');
        }
        await page.waitForSelector('.lean-nl-result .lean-result', {timeout: 300000}).catch(async err => {
            const shown = await page.$$eval('.modal', modals => modals.map(modal => modal.innerText).join('\n---\n'));
            throw new Error('No verdicts in the ConstraintManager. It shows:\n' + shown + '\n' + err.message);
        });
        assert.equal(await page.$('.lean-nl-result .lean-run-record'), null, 'a run record was offered');
        assert.deepEqual(failed, [], 'The page could not load everything');
    } finally {
        await browser.close();
    }
}

async function tryServer(title, folder, login) {
    const port = await freePort();
    const base = 'http://127.0.0.1:' + port;
    testConfig(folder, port, login);
    if (login) {
        run(folder, 'node', ['-e', `process.env.NODE_ENV = 'test';
const config = require('./config'), webgme = require('webgme');
webgme.addToRequireJsPaths(config);
const Auth = require('webgme-engine/src/server/middleware/auth/gmeauth'), auth = new Auth(null, config);
auth.connect().then(() => auth.addUser('${USER}', 'tester@example.com', '${PASSWORD}', true, {overwrite: true}))
    .then(() => auth.unload()).then(() => process.exit(0), err => { console.error(err); process.exit(1); });`]);
    }
    const server = await start(folder, port);
    try {
        const owner = login ? USER : 'guest';
        let headers = {};
        let token;
        if (login) {
            const refused = await fetch(base + '/api/projects');
            assert.equal(refused.status, 401, 'Without login the server should refuse');
            headers = {Authorization: 'Basic ' + Buffer.from(USER + ':' + PASSWORD).toString('base64')};
            token = (await (await fetch(base + '/api/user/token', {headers})).json()).webgmeToken;
            assert(token, 'No login token');
            headers = {Authorization: 'Bearer ' + token};
        }
        const made = await fetch(base + '/api/projects/' + owner + '/Signals', {method: 'PUT',
            headers: Object.assign({'Content-Type': 'application/json'}, headers), body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})});
        assert.equal(made.status, 204, 'The sample project was not created');
        // All at once: every check has a folder of its own on the server, so they run side by side.
        await Promise.all(Object.keys(expected).map(name => checkRules(base, headers, owner, 'Signals', name, expected[name])));
        await openTab(base, token, owner, 'Signals', Object.values(expected)[0].node,
            Object.values(expected)[0].scope);
        log('ok: ' + title + ', WebGME ' + version(folder, 'webgme') + ', webgme-lean ' + version(folder, 'webgme-lean'));
    } catch (err) {
        err.message = title + ': ' + err.message + '\nEnd of the server\'s output:\n' +
            fs.readFileSync(path.join(folder, 'output.log'), 'utf8').slice(-2000);
        throw err;
    } finally {
        server.kill();
    }
}

async function main() {
    let spec = process.argv[2];
    if (!spec) {
        const name = run(ROOT, 'npm', ['pack', '--pack-destination', work]).trim().split('\n').pop();
        spec = path.join(work, name);
    } else if (fs.existsSync(spec)) {
        spec = path.resolve(spec);
    }
    const plain = plainServer(spec);
    for (const file of ['LICENSE', 'THIRD-PARTY-NOTICES.txt', 'lean/lean-toolchain', 'lean/WebGMELean/Coverage.lean',
        'src/plugins/CheckWithLean/CheckWithLean.js', 'src/routers/evidence/evidence.js', 'webgme-setup.json']) {
        assert(fs.existsSync(path.join(plain, 'node_modules/webgme-lean', file)), 'The package lacks ' + file);
    }
    // What a WebGME server does not need stays in the repository.
    for (const file of ['dist', 'docs', 'src/seeds', 'theories', 'examples', 'app.js']) {
        assert(!fs.existsSync(path.join(plain, 'node_modules/webgme-lean', file)), 'The package holds ' + file);
    }
    assert(!fs.existsSync(path.join(plain, 'node_modules/webgme-lean/node_modules/webgme')), 'A second copy of WebGME was installed');
    await tryServer('plain server', plain, false);
    if (process.env.MONGO_URL) {
        await tryServer('plain server with login', plain, true);
    } else {
        log('left out: server with login (set MONGO_URL)');
    }
    await tryServer('webgme-cli studio', studio(spec), false);
}

main().then(() => 0, err => {
    console.error(err.stack);
    return 1;
}).then(code => {
    if (process.env.KEEP) {
        log('kept ' + work);
    } else {
        fs.rmSync(work, {recursive: true, force: true});
    }
    process.exit(code);
});
