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

    async function run(rules, options) {
        var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({projectId: guest + '+Signals', branchName: 'master', activeNode: '/682825457',
                pluginConfig: Object.assign({scope: 'Compound', text: 'constraintset Docs for Compound\n\n' + rules}, options)})
        });
        var result = await response.json();
        assert.strictEqual(response.status, 200, JSON.stringify(result));
        return result;
    }

    async function labels(rules, options) {
        var response = await fetch(server.getUrl() + '/api/plugin/CheckWithLean/run', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({projectId: guest + '+Signals', branchName: 'master', activeNode: '/682825457',
                pluginConfig: Object.assign({scope: 'Compound', text: 'constraintset Docs for Compound\n\n' + rules}, options)})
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
        assert(evidence.meaning.some(function (item) { return /_holds_from_text$/.test(item.theorem || ''); }));
        assert(evidence.meaning.some(function (item) { return /_broken_from_text$/.test(item.theorem || ''); }));
        // Task 5: each about the rule that Lean read from the text of the rule set.
        evidence.meaning.filter(function (item) { return item.status === 'proved'; }).forEach(function (item) {
            assert.strictEqual(item.fromText, true, JSON.stringify(item));
        });
    });

    // docs/rechecking.md: the run record, downloaded and unpacked anywhere, rechecks its claims with Lean alone, and a
    // proof changed to sorry is caught.
    it('gives a run record that anyone can recheck with Lean alone', async function () {
        var os = require('os'),
            AdmZip = require('adm-zip'),
            spawnSync = require('child_process').spawnSync;
        var text = fs.readFileSync(path.join(root, 'docs/constraint-tutorial.md'), 'utf8');
        var rules = text.match(/```constraints\n[\s\S]*?```/g).map(function (block) {
            return block.replace(/```(constraints)?/g, '').replace(/^constraintset .*$/m, '');
        }).join('\n');
        var result = await run(rules);
        var zip = await fetch(server.getUrl() + '/rest/blob/download/' + result.artifacts[0]);
        var folder = fs.mkdtempSync(path.join(os.tmpdir(), 'webgme-lean-recheck-'));
        new AdmZip(Buffer.from(await zip.arrayBuffer())).extractAllTo(folder, true);
        var bundle = path.join(folder, 'recheck');
        var env = Object.assign({}, process.env);
        delete env.WEBGME_LEAN_DIR;
        var first = spawnSync('bash', ['recheck.sh'], {cwd: bundle, env: env, encoding: 'utf8', timeout: 600000});
        var claims = fs.readFileSync(path.join(bundle, 'claims.tsv'), 'utf8').trim().split('\n');
        assert.strictEqual(first.status, 0, first.stdout + first.stderr);
        assert.match(first.stdout, new RegExp(claims.length + ' of ' + claims.length + ' claims rechecked'));
        assert(claims.some(function (line) { return /_broken\t/.test(line); }), claims.join('\n'));
        assert(claims.some(function (line) { return /_agrees\t/.test(line); }), claims.join('\n'));
        // One proof replaced by sorry: that claim, and only claims resting on it, are no longer accepted.
        var verdictFile = path.join(bundle, 'Generated', 'Verdict.lean');
        var verdict = fs.readFileSync(verdictFile, 'utf8');
        var broken = verdict.match(/^theorem (\S+_broken) : .* := by decide \+kernel$/m);
        assert(broken, 'a broken rule in Verdict.lean');
        fs.writeFileSync(verdictFile, verdict.replace(broken[0], broken[0].replace(/by decide \+kernel$/, 'by sorry')));
        var second = spawnSync('bash', ['recheck.sh'], {cwd: bundle, env: env, encoding: 'utf8', timeout: 600000});
        assert.strictEqual(second.status, 1, second.stdout + second.stderr);
        assert.match(second.stdout, new RegExp('NOT ACCEPTED +' + broken[1] + ' +\\(rests on sorryAx\\)'));
        fs.rmSync(folder, {recursive: true, force: true});
    });

    // research/translation-check/plan.md, Task 4: the model is read a second time, from WebGME's export without its core, and
    // found the same; and giving Lean only the nodes the rules read ("Constraints only") changes no verdict.
    it('proves the project in shape, reads the model twice and finds the same, and Constraints only changes no verdict', async function () {
        var text = fs.readFileSync(path.join(root, 'docs/constraint-tutorial.md'), 'utf8');
        var rules = text.match(/```constraints\n[\s\S]*?```/g).map(function (block) {
            return block.replace(/```(constraints)?/g, '').replace(/^constraintset .*$/m, '');
        }).join('\n');
        var result = await run(rules, {compareReading: true, byMeaning: false});
        var evidence = await (await fetch(server.getUrl() + '/rest/blob/view/' + result.artifacts[0] + '/evidence.json')).json();
        assert(evidence.reading && evidence.reading.nodes > 50, JSON.stringify(evidence.reading));
        // Before any rule: GUIDs, containers and bases of the nodes the check relies on, each claim proved in Lean.
        assert.deepStrictEqual(evidence.structure.map(function (rule) { return [rule.name, rule.verdict]; }),
            [['GuidsUnique', 'holds'], ['NoLoops', 'holds'], ['Containers', 'holds'], ['Bases', 'holds']]);
        assert(evidence.structureNodes > evidence.reading.nodes, String(evidence.structureNodes));
        // Constraints only refuses rules that need the whole model (`.children`, `.siblings`, ...): compare the others.
        var refused = await labels(rules, {constraintsOnly: true, byMeaning: false});
        var kept = rules.split(/^(?=constraint |define )/m).filter(function (chunk) {
            var name = (/^constraint (\w+)/.exec(chunk) || [])[1];
            return !name || !/^Not a valid rule/.test(refused[name]);
        }).join('');
        var part = await labels(kept, {constraintsOnly: true, byMeaning: false});
        assert(Object.keys(part).length > 15, JSON.stringify(part));
        Object.keys(part).forEach(function (name) {
            assert.match(part[name], /^(Holds|Broken)/, name + ': ' + part[name]);
        });
        assert.deepStrictEqual(part, await labels(kept, {constraintsOnly: false, byMeaning: false}));
    });

    it('finds what the README shows', async function () {
        var text = fs.readFileSync(path.join(root, 'README.md'), 'utf8');
        var block = text.split('\n## Try it')[1].match(/```\n\s*constraint [\s\S]*?```/)[0].replace(/```/g, '').replace(/^ {3}/gm, '');
        assert.deepStrictEqual(await labels(block), {InputsFed: 'Broken at 1 element', OutputsArrive: 'Holds'});
    });
});
