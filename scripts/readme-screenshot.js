/**
 * Takes the picture at the top of README.md again: docs/images/check-with-lean.png.
 *
 *   node scripts/readme-screenshot.js
 *
 * It does what "Try it" in README.md says, with the rules of that section: it starts this folder's server, makes a project
 * from the seed SignalFlowSystem, opens FM Receiver in the ConstraintManager, adds the rules, checks them with Lean and
 * takes the picture of the result. Run it before a release whenever the dialog or its words changed (docs/releasing.md).
 *
 *   BROWSER_CHANNEL=chrome   use the installed Chrome instead of Playwright's own browser
 *                            (which `npx playwright install chromium-headless-shell` gets)
 */
'use strict';

const assert = require('assert');
const fs = require('fs');
const net = require('net');
const path = require('path');
const {spawn} = require('child_process');
const {chromium} = require('playwright');

const ROOT = path.join(__dirname, '..');
const PICTURE = path.join(ROOT, 'docs/images/check-with-lean.png');
const PROJECT = 'SignalFlowSystem';
const MODEL = 'FM Receiver';
const SCOPE = 'Compound';
const wait = ms => new Promise(resolve => setTimeout(resolve, ms));

// The rules are the ones the reader is told to type, so the picture and the text cannot drift apart.
function rulesOfReadme() {
    const readme = fs.readFileSync(path.join(ROOT, 'README.md'), 'utf8');
    const section = readme.slice(readme.indexOf('## Try it'), readme.indexOf('## Writing rules'));
    const blocks = [];
    let open = null;
    section.split('\n').forEach(line => {
        if (/^\s*```/.test(line)) {
            if (open) {
                blocks.push(open.join('\n'));
            }
            open = open ? null : [];
        } else if (open) {
            open.push(line);
        }
    });
    const rules = blocks.find(block => /^\s*constraint /.test(block));
    assert(rules, 'README.md has no rules under "Try it"');
    return rules.split('\n').map(line => line.replace(/^ {3}/, '')).join('\n').trim();
}

function freePort() {
    return new Promise((resolve, reject) => {
        const server = net.createServer();
        server.on('error', reject);
        server.listen(0, '127.0.0.1', () => {
            const port = server.address().port;
            server.close(() => resolve(port));
        });
    });
}

async function start(port, output) {
    // WebGME reads WEBGME_server_port as config.server.port.
    const env = Object.assign({}, process.env, {WEBGME_server_port: String(port), LLM_BASE_URL: 'http://127.0.0.1:9/v1'});
    const server = spawn('node', ['app.js'], {cwd: ROOT, env, stdio: ['ignore', output, output]});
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
    throw new Error('The server did not start, see ' + path.join(ROOT, 'server.log'));
}

async function main() {
    const rules = rulesOfReadme();
    const port = await freePort();
    const base = 'http://127.0.0.1:' + port;
    const server = await start(port, fs.openSync(path.join(ROOT, 'server.log'), 'w'));
    let browser;
    try {
        const made = await fetch(base + '/api/projects/guest/' + PROJECT, {method: 'PUT',
            headers: {'Content-Type': 'application/json'}, body: JSON.stringify({type: 'file', seedName: PROJECT})});
        assert.equal(made.status, 204, 'The project was not made from the seed');

        browser = await chromium.launch(process.env.BROWSER_CHANNEL ? {channel: process.env.BROWSER_CHANNEL} : {});
        const page = await (await browser.newContext({viewport: {width: 1400, height: 880}})).newPage();
        await page.goto(base + '/?project=' + encodeURIComponent('guest+' + PROJECT));

        // Step 2 of "Try it": open the model, choose the tab.
        await page.locator('.tree-browser, .fancytree-container').getByText(MODEL, {exact: true}).first().dblclick();
        await page.getByText('ConstraintManager', {exact: true}).click();
        await page.waitForSelector('.lean-editor-monaco .monaco-editor .view-line', {timeout: 60000});

        // Step 3: the scope, and the rules below the first line.
        await page.locator('[title="Scope concept"]').click();
        await page.locator('.dropdown-menu:visible').getByText(SCOPE, {exact: true}).click();
        await page.waitForFunction(scope => document.querySelector('.lean-editor-monaco .view-lines').textContent
            .replace(/\u00a0/g, ' ').includes('for ' + scope), SCOPE);
        await page.evaluate(text => new Promise((resolve, reject) => {
            window.require(['vs/editor/editor.main'], () => {
                const model = window.monaco.editor.getModels()[0];
                model.setValue(model.getValue().split('\n')[0] + '\n' + text + '\n');
                resolve();
            }, reject);
        }), rules);

        // Step 4: check. The first check also compiles the Lean library, which takes minutes.
        await page.locator('[title="Check a ' + SCOPE + ' with Lean"]').click();
        const dialog = page.locator('.modal:visible');
        const choice = dialog.locator('select');
        // Models inside it are offered too, as "Amp (/FM Receiver/Amp)": take the one that starts with the name.
        const option = choice.locator('option', {hasText: new RegExp('^\\s*' + MODEL + ' \\(')}).first();
        await option.waitFor({state: 'attached', timeout: 60000});
        const value = await option.getAttribute('value');
        await choice.selectOption(value);
        await dialog.getByRole('button', {name: 'Run Lean'}).click();
        await dialog.locator('.lean-result').first().waitFor({timeout: 30 * 60 * 1000});
        await page.mouse.move(700, 870);        // off the dialog, so nothing is drawn as hovered
        await wait(500);

        await page.screenshot({path: PICTURE});
        console.log('Wrote ' + path.relative(ROOT, PICTURE) + ':');
        console.log((await dialog.locator('.lean-nl-result').innerText()).split('\n').filter(Boolean).slice(0, 12).join('\n'));
    } finally {
        if (browser) {
            await browser.close();
        }
        server.kill();
    }
}

main().catch(err => {
    console.error(err);
    process.exit(1);
});
