/*eslint-env node, mocha*/
/**
 * The tutorial (docs/tutorial.md) sets up a studio with the same lines as docs/packaging.md, which test/install/run.js
 * runs. If one changes, the other must follow.
 */
describe('The tutorial', function () {
    var assert = require('assert'),
        fs = require('fs'),
        path = require('path'),
        docs = path.join(__dirname, '../../docs');

    function blocks(text, language) {
        var found = [],
            fence = new RegExp('```' + language + '\\n([\\s\\S]*?)```', 'g'),
            match;
        while ((match = fence.exec(text))) {
            found.push(match[1]);
        }
        return found;
    }

    function section(text, heading) {
        var start = text.indexOf(heading);
        assert(start >= 0, 'No section ' + heading);
        var rest = text.slice(start + heading.length);
        var next = rest.search(/\n## /);
        return next < 0 ? rest : rest.slice(0, next);
    }

    var lines = function (block) {
        return block.split('\n').map(function (line) { return line.replace(/#.*/, '').trim(); }).filter(Boolean);
    };

    it('adds webgme-lean with the lines of the installation guide', function () {
        var guide = section(fs.readFileSync(path.join(docs, 'packaging.md'), 'utf8'), '## A studio made with webgme-cli');
        var tutorial = section(fs.readFileSync(path.join(docs, 'tutorial.md'), 'utf8'), '## 3. Add webgme-lean');
        var optional = /leanllm/;
        assert.deepStrictEqual(lines(blocks(tutorial, 'bash')[0]),
            lines(blocks(guide, 'bash')[0]).filter(function (line) { return !optional.test(line); }));
        assert.strictEqual(blocks(tutorial, 'js')[0], blocks(guide, 'js')[0]);
    });
});
