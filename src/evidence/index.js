'use strict';

const fs = require('fs');
const {createClient} = require('./webgme');
const {createService} = require('./service');
const {openStore} = require('./store');

/**
 * Read a settings file: {port, webgmeUrl, mongoUri, projects: [{projectId, branch?, constraintsOnly?}], pageUrl?, notify?}.
 * Which elements are checked comes from the model: every element that a rule set of the project or of one of its
 * libraries is written for.
 */
function readSettings(file) {
    const settings = JSON.parse(fs.readFileSync(file, 'utf8'));
    if (!Array.isArray(settings.projects) || !settings.projects.every(project => typeof project.projectId === 'string')) {
        throw new Error(file + ' needs "projects": [{"projectId": "owner+name"}, ...].');
    }
    return settings;
}

async function start(settingsFile) {
    const settings = readSettings(settingsFile);
    const log = line => console.log(new Date().toISOString() + ' ' + line);
    const store = await openStore(settings.mongoUri);
    const service = createService({
        store: store, webgme: createClient(settings.webgmeUrl), projects: settings.projects,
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
