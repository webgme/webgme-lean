'use strict';

// The few WebGME REST calls the evidence service needs. Everything recorded is read back from WebGME here.
//
// `headersFor(userId)` gives the headers that make a call on that user's behalf (a token WebGME made for them), so a
// check sees exactly what that user may see. `as(userId)` gives a client that calls as that user.
//
// `takeRecord(name)` gives the run record that a check left on the server (leanRun.takeRecord), as {path: text}. The
// record does not go through WebGME's blob storage: the evidence store keeps it in its own database.

const RECORD_MESSAGE = /^Run record for the evidence store: (\S+)$/;

function createClient(baseUrl, headersFor, userId, takeRecord) {
    async function headers(extra) {
        const own = headersFor && userId ? await headersFor(userId) : {};
        return Object.assign({}, own, extra);
    }

    async function request(path, options) {
        options = Object.assign({}, options);
        options.headers = await headers(options.headers);
        const response = await fetch(baseUrl + path, options);
        if (!response.ok) {
            throw new Error('WebGME answered ' + response.status + ' for ' + path.split('?')[0]);
        }
        return response.json();
    }

    function projectPath(projectId) {
        const split = projectId.indexOf('+');
        return '/api/projects/' + encodeURIComponent(projectId.slice(0, split)) + '/' +
            encodeURIComponent(projectId.slice(split + 1));
    }

    async function runCheck(projectId, commitHash, check, generateOnly, listTargets, recordFolder) {
        const result = await request('/api/plugins/CheckWithLean/run', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({
                projectId: projectId,
                // The plugin has to start somewhere; it then moves to the commit in its configuration.
                branchName: check.branch || 'master',
                activeNode: check.node,
                activeSelection: [],
                pluginConfig: {
                    scope: check.scope, text: check.text, generateOnly: generateOnly, commitHash: commitHash,
                    constraintsOnly: !!check.constraintsOnly, listTargets: !!listTargets, recordFolder: !!recordFolder
                }
            })
        });
        if (result.error) {
            throw new Error(result.error);
        }
        return result;
    }

    return {
        // One message to the clients that have the project open (WebGME's POST .../notification).
        as: user => createClient(baseUrl, headersFor, user, takeRecord),
        notify: async (projectId, message, url) => fetch(baseUrl + projectPath(projectId) + '/notification', {
            method: 'POST',
            headers: await headers({'Content-Type': 'application/json'}),
            body: JSON.stringify({message: message, url: url})
        }).then(response => {
            if (!response.ok) {
                throw new Error('WebGME answered ' + response.status + ' for the notification');
            }
        }),
        commits: (projectId, count) => request(projectPath(projectId) + '/commits?n=' + count),
        commit: (projectId, hash) => request(projectPath(projectId) + '/commits/' + encodeURIComponent(hash)),

        // The elements that a rule set of the project or of a library is written for, with the sources of those sets.
        async targets(projectId, commitHash, branch) {
            const result = await runCheck(projectId, commitHash, {node: '', branch: branch, scope: '', text: ''}, false, true);
            const text = (result.messages || []).map(message => message.message).join('\n');
            const match = /Targets: (\[.*\])/.exec(text);
            if (!match) {
                throw new Error(text || 'No targets were listed.');
            }
            return JSON.parse(match[1]);
        },

        // The key of the Lean input this commit generates, without running Lean.
        async inputHash(projectId, commitHash, check) {
            const result = await runCheck(projectId, commitHash, check, true);
            const text = (result.messages || []).map(message => message.message).join('\n');
            const match = /Input hash: ([0-9a-f]{64})/.exec(text);
            if (!match) {
                throw new Error(text || 'No Lean input was generated.');
            }
            return match[1];
        },

        // Run Lean, and return the evidence record together with the whole run record ({path: text}).
        async check(projectId, commitHash, check) {
            const result = await runCheck(projectId, commitHash, check, false, false, true);
            const messages = (result.messages || []).map(message => message.message);
            const named = messages.map(text => RECORD_MESSAGE.exec(text)).find(Boolean);
            if (!named) {
                throw new Error(messages.join('\n') || 'The check left no run record.');
            }
            const files = takeRecord(named[1]);
            if (!files['evidence.json']) {
                throw new Error(messages.join('\n') || 'The run record holds no evidence.');
            }
            return {evidence: JSON.parse(files['evidence.json']), files: files};
        }
    };
}

module.exports = {createClient: createClient};
