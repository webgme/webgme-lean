/*eslint-env node, mocha*/
/**
 * The limits of a server (config.plugin.CheckWithLean, src/common/leanRun.js) on a real check: when Lean runs out of
 * the memory it may use, the rules get no verdict, never a wrong one. And what Lean could not decide under the limit is
 * not kept for later: a server with enough memory then checks the same project and gets verdicts. FM Receiver of
 * WebGME's SignalFlowSystem seed.
 */
describe('CheckWithLean under the limits of a server', function () {
    var testFixture = require('../../globals'),
        assert = require('assert'),
        guest = testFixture.getGmeConfig().authentication.guestAccount,
        RULES = 'constraintset Limits for Compound\n\n' +
            'constraint InputsFed [error]\nforall i in descendants(Input): exists f in descendants(Flow): f->dst == i\n';

    this.timeout(300000);

    // A server with these limits, the SignalFlowSystem seed as project `name`, and one check of RULES on FM Receiver.
    async function checkWith(limits, name) {
        var gmeConfig = testFixture.getGmeConfig();
        var server;
        gmeConfig.plugin.CheckWithLean = limits;
        server = new testFixture.WebGME.standaloneServer(gmeConfig);
        await server.start();
        try {
            var created = await fetch(server.getUrl() + '/api/projects/' + guest + '/' + name, {
                method: 'PUT',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})
            });
            assert.strictEqual(created.status, 204);
            var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({projectId: guest + '+' + name, branchName: 'master', activeNode: '/682825457',
                    pluginConfig: {scope: 'Compound', text: RULES}})
            });
            var result = await response.json();
            var labels = [];
            if (result.artifacts && result.artifacts[0]) {
                var file = await fetch(server.getUrl() + '/rest/blob/view/' + result.artifacts[0] + '/results.json');
                if (file.ok) {
                    labels = ((await file.json()).constraints || []).map(function (rule) { return rule.label; });
                }
            }
            return {labels: labels, text: JSON.stringify(result.messages || []) + ' ' + labels.join(' ')};
        } finally {
            await new Promise(function (resolve) { server.stop(resolve); });
        }
    }

    it('gives no verdict when Lean runs out of memory, and keeps nothing of it for a server with enough', async function () {
        // 250 MB: enough for Lean to start and reach the structure check, too little to decide it. With less, Lean
        // stops before anything could be kept; with 400 MB it decides the rule.
        var starved = await checkWith({memoryMB: Number(process.env.LIMIT_MB || 250)}, 'Limits');
        starved.labels.forEach(function (label) {
            assert.ok(!/^(Holds|Broken)\b/.test(label), 'a verdict under a memory limit too small for Lean: ' + starved.text);
        });
        assert.match(starved.text, /memory|No verdict|not finish|did not/i, starved.text);

        // The same project again, with the default limits: Lean must decide it, not reuse the undecided answers.
        var fed = await checkWith({}, 'Limits');
        assert.ok(fed.labels.length > 0, fed.text);
        fed.labels.forEach(function (label) {
            assert.ok(/^(Holds|Broken)\b/.test(label), 'no verdict with enough memory: ' + fed.text);
        });
    });
});
