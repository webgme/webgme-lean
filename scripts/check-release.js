/**
 * Is this folder ready to be released as the given tag?
 *
 *   node scripts/check-release.js v0.1.0
 *
 * The rules are in docs/releasing.md.
 */
'use strict';

const fs = require('fs');
const path = require('path');

const root = path.join(__dirname, '..');
const tag = process.argv[2] || '';
const read = file => fs.readFileSync(path.join(root, file), 'utf8');
const pkg = JSON.parse(read('package.json'));
const version = pkg.version;
const locked = JSON.parse(fs.readFileSync(path.join(root, 'package-lock.json'), 'utf8')).version;
const sections = fs.readFileSync(path.join(root, 'CHANGELOG.md'), 'utf8').split(/^## /m).slice(1);
const section = name => sections.find(text => text.startsWith('[' + name + ']'));
const entries = text => /^- /m.test(text || '');
const problems = [];

if (tag !== 'v' + version) {
    problems.push('The tag is "' + tag + '", but package.json says ' + version + ', so it should be v' + version + '.');
}
if (locked !== version) {
    problems.push('package-lock.json says ' + locked + '. Run npm install.');
}
if (!version.includes('-')) {        // The changes of a trial version stay under Unreleased.
    checkChangelog();
}
checkDocuments();

function checkChangelog() {
    if (!section(version)) {
        problems.push('CHANGELOG.md has no section for ' + version + '.');
    } else if (!/^\[[^\]]+\] - \d{4}-\d{2}-\d{2}\s*$/.test(section(version).split('\n')[0]) || !entries(section(version))) {
        problems.push('The changelog section needs a title like "## [' + version + '] - 2027-01-04" and at least one entry.');
    }
    if (entries(section('Unreleased'))) {
        problems.push('CHANGELOG.md still has entries under Unreleased. Move them to ' + version + '.');
    }
}

// The documents a user installs by must name the versions that package.json and lean-toolchain ask for.
function checkDocuments() {
    const least = range => range.replace(/^\D*/, '').replace(/\.0$/, '');          // ">=22.12.0" is written "22.12"
    const lean = read('lean/lean-toolchain').trim().replace(/^.*:v/, '');
    const needs = [
        ['README.md', 'Node ' + least(pkg.engines.node)],
        ['docs/packaging.md', 'Node ' + least(pkg.engines.node)],
        ['docs/packaging.md', 'WebGME ' + least(pkg.peerDependencies.webgme)],
        ['CHANGELOG.md', 'Lean ' + lean]
    ];
    needs.forEach(([file, words]) => {
        if (!read(file).includes(words)) {
            problems.push(file + ' does not say "' + words + '", which is what this version needs.');
        }
    });
    if (/Not on npm yet/.test(read('docs/packaging.md'))) {
        problems.push('docs/packaging.md still says "Not on npm yet". Take that line out: this version goes to npm.');
    }
}

problems.forEach(problem => console.error(problem));
console.log(problems.length ? 'Not ready.' : 'Ready to release ' + version + '.');
process.exit(problems.length ? 1 : 0);
