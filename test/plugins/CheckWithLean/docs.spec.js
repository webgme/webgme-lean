/*eslint-env node, mocha*/
/**
 * Does Lean accept the rules in the documentation, and find what the text says? Runs the CheckWithLean plugin with every rule of
 * docs/constraint-tutorial.md and README.md on FM Receiver, the model of WebGME's SignalFlowSystem seed.
 */
describe('CheckWithLean on the rules in the documentation', function () {
    var testFixture = require('../../globals'),
        assert = require('assert'),
        fs = require('fs'),
        path = require('path'),
        gmeConfig = testFixture.getGmeConfig(),
        guest = gmeConfig.authentication.guestAccount,
        root = path.join(__dirname, '../../..'),
        server;

    this.timeout(300000);

    before(function (done) {
        server = new testFixture.WebGME.standaloneServer(gmeConfig);
        server.start().then(function () {
            return fetch(server.getUrl() + '/api/projects/' + guest + '/Signals', {
                method: 'PUT',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({type: 'file', seedName: 'SignalFlowSystem'})
            });
        }).then(function (response) {
            assert.strictEqual(response.status, 204);
        }).nodeify(done);
    });

    after(function (done) {
        server.stop(done);
    });

    async function run(rules) {
        var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({projectId: guest + '+Signals', branchName: 'master', activeNode: '/682825457',
                pluginConfig: {scope: 'Compound', text: 'constraintset Docs for Compound\n\n' + rules}})
        });
        var result = await response.json();
        assert.strictEqual(response.status, 200, JSON.stringify(result));
        return result;
    }

    async function labels(rules) {
        var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({projectId: guest + '+Signals', branchName: 'master', activeNode: '/682825457',
                pluginConfig: {scope: 'Compound', text: 'constraintset Docs for Compound\n\n' + rules}})
        });
        var result = await response.json();
        var found = {};
        assert.strictEqual(response.status, 200, JSON.stringify(result));
        var file = await fetch(server.getUrl() + '/rest/blob/view/' + result.artifacts[0] + '/results.json');
        (await file.json()).constraints.forEach(function (rule) {
            found[rule.name] = rule.label + (/^Not a|^No v/.test(rule.label) ? ': ' + rule.detail : '');
        });
        return found;
    }

    it('finds what the tutorial says', async function () {
        var text = fs.readFileSync(path.join(root, 'docs/constraint-tutorial.md'), 'utf8');
        var rules = text.match(/```constraints\n[\s\S]*?```/g).map(function (block) {
            return block.replace(/```(constraints)?/g, '').replace(/^constraintset .*$/m, '');
        }).join('\n');
        var expected = {};
        rules.split(/^constraint /m).slice(1).forEach(function (rule) {
            expected[rule.match(/^\w+/)[0]] = rule.match(/^\/\/ Result: (.*)$/m)[1];
        });
        assert(Object.keys(expected).length > 15);
        assert.deepStrictEqual(await labels(rules), expected);
    });

    it('accepts the common patterns of the tutorial', async function () {
        var section = fs.readFileSync(path.join(root, 'docs/constraint-tutorial.md'), 'utf8').split('\n## Common patterns')[1].split('\n## ')[0];
        var patterns = section.match(/\| `[^`]+` \|$/gm).map(function (cell) {
            return cell.slice(3, -3);
        }).filter(function (rule) { return rule.indexOf('...') === -1; });
        var found = await labels(patterns.map(function (rule, i) {
            return 'constraint P' + i + ' [error]\n' + rule;
        }).join('\n'));
        assert(patterns.length > 5);
        Object.keys(found).forEach(function (name) {
            assert.match(found[name], /^(Holds|Broken)/, patterns[name.slice(1)] + ': ' + found[name]);
        });
    });

    // research/translation-check/plan.md, Task 2: for every rule of the tutorial, the generated Lean is proved to say what the
    // rule means, or the rule uses a form the check does not cover yet. A proof that fails is a mistake of the generator.
    // Task 3: for those rules, the verdict is also proved of the model as WebGME reports it.
    it('proves that the generated Lean of each tutorial rule says what the rule means', async function () {
        var text = fs.readFileSync(path.join(root, 'docs/constraint-tutorial.md'), 'utf8');
        var rules = text.match(/```constraints\n[\s\S]*?```/g).map(function (block) {
            return block.replace(/```(constraints)?/g, '').replace(/^constraintset .*$/m, '');
        }).join('\n');
        var result = await run(rules);
        var file = await fetch(server.getUrl() + '/rest/blob/view/' + result.artifacts[0] + '/evidence.json');
        var evidence = await file.json();
        var translation = evidence.translation;
        var failed = translation.filter(function (item) { return item.status === 'failed'; });
        assert.deepStrictEqual(failed, []);
        assert(translation.filter(function (item) { return item.status === 'proved'; }).length >= 10,
            JSON.stringify(translation));
        // Task 3: each of those verdicts is derived again from what the rule means, in the model as WebGME reports it.
        // Rules that hold start from Check.lean, broken ones from Verdict.lean; both kinds are in the tutorial.
        assert.deepStrictEqual(evidence.meaning.filter(function (item) { return item.status === 'proved'; }).map(function (item) {
            return item.constraint;
        }), translation.filter(function (item) { return item.status === 'proved'; }).map(function (item) {
            return item.constraint;
        }), JSON.stringify(evidence.meaning));
        assert(evidence.meaning.some(function (item) { return /_holds_by_meaning$/.test(item.theorem || ''); }));
        assert(evidence.meaning.some(function (item) { return /_broken_by_meaning$/.test(item.theorem || ''); }));
    });

    it('finds what the README shows', async function () {
        var text = fs.readFileSync(path.join(root, 'README.md'), 'utf8');
        var block = text.split('\n## Try it')[1].match(/```\n\s*constraint [\s\S]*?```/)[0].replace(/```/g, '').replace(/^ {3}/gm, '');
        assert.deepStrictEqual(await labels(block), {InputsFed: 'Broken at 1 element', OutputsArrive: 'Holds'});
    });
});
