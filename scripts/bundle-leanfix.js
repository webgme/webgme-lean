/**
 * Rebuilds src/common/leanFix.js from src/generator/leanFix.ts, and the server's nl-bundle.js. The bundle is committed so the
 * WebGME client and plugins can load it without a TypeScript step:
 *
 *   npm run bundle
 *   npm run bundle -- --check    only compares; fails if a committed bundle is out of date (npm test runs this)
 *
 * The wrapper works under RequireJS (`webgme-lean/leanFix`) and Node (`require('./leanFix')`).
 */
'use strict';

var path = require('path');
var fs = require('fs');
var esbuild = require('esbuild');

var root = path.join(__dirname, '..');
var check = process.argv.indexOf('--check') !== -1;
var stale = [];

// Writes a bundle, or with --check notes it when the file on disk differs.
function emit(file, text) {
    var name = path.relative(root, file);
    if (check) {
        if (!fs.existsSync(file) || fs.readFileSync(file, 'utf8') !== text) {
            stale.push(name);
        }
        return;
    }
    fs.writeFileSync(file, text);
    console.log('wrote ' + name);
}
var out = path.join(root, 'src/common/leanFix.js');

var built = esbuild.buildSync({
    entryPoints: [path.join(root, 'src/generator/leanFix.ts')],
    bundle: true,
    format: 'iife',
    globalName: 'WebGMELeanFix',
    target: 'es2020',
    write: false
});

var body = built.outputFiles[0].text;
var text = '(function (root, factory) {\n' +
    '    if (typeof module === \'object\' && module && module.exports) {\n' +
    '        module.exports = factory();\n' +
    '    } else if (typeof define === \'function\' && define.amd) {\n' +
    '        define([], factory);\n' +
    '    }\n' +
    '}(this, function () {\n' +
    body +
    '\nreturn WebGMELeanFix;\n' +
    '}));\n';

emit(out, text);

// The server side of Describe and Explain.
var nl = path.join(root, 'src/routers/leanllm/nl-bundle.js');
emit(nl, esbuild.buildSync({
    entryPoints: [path.join(root, 'src/routers/leanllm/nl-entry.ts')],
    bundle: true,
    platform: 'node',
    format: 'cjs',
    outfile: nl,
    write: false
}).outputFiles[0].text);

if (stale.length) {
    console.error('Out of date: ' + stale.join(', ') + '. Run npm run bundle and commit the result.');
    process.exit(1);
}
