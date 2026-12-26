'use strict';

const fs = require('fs');
const path = require('path');
const {createClient} = require('./webgme');
const {createService} = require('./service');
const {openStore} = require('./store');

/**
 * Read a settings file. Each check names a constraint file; its concept is taken from the file's
 * `constraintset <Name> for <Concept>` line. File names are relative to the settings file.
 */
function readSettings(file) {
    const settings = JSON.parse(fs.readFileSync(file, 'utf8'));
    settings.checks = settings.checks.map(check => {
        const text = fs.readFileSync(path.resolve(path.dirname(file), check.constraints), 'utf8');
        const scope = /^\s*constraintset\s+\S+\s+for\s+(«[^»\n]*»|\S+)/m.exec(text);
        if (!scope) {
            throw new Error(check.constraints + ' has no "constraintset <Name> for <Concept>" line.');
        }
        return Object.assign({}, check, {text: text, scope: scope[1].replace(/^«|»$/g, '')});
    });
    return settings;
}

async function start(settingsFile) {
    const settings = readSettings(settingsFile);
    const log = line => console.log(new Date().toISOString() + ' ' + line);
    const store = await openStore(settings.mongoUri);
    const service = createService({
        store: store, webgme: createClient(settings.webgmeUrl), checks: settings.checks,
        webgmeUrl: settings.webgmeUrl, pageUrl: settings.pageUrl, notify: settings.notify, log: log
    });
    // Local only: the service has no login. The WebGME server passes its page on at /evidence.
    const server = service.app.listen(settings.port, '127.0.0.1', () => {
        log('evidence service on http://127.0.0.1:' + settings.port);
        service.catchUp().catch(err => log('catch-up failed: ' + err.message));
    });
    async function stop() {
        server.close();
        await service.stop();
        await store.close();
    }
    ['SIGINT', 'SIGTERM'].forEach(signal => process.once(signal, () => {
        // A check that is under way is queued again on the next start.
        process.exit(0);
    }));
    return {stop: stop};
}

module.exports = {start: start, readSettings: readSettings};
