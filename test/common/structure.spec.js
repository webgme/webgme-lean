/*eslint-env node, mocha*/
/**
 * The structure check (src/common/projectStructure.js, lean/WebGMELean/Structure.lean): GUIDs, containers and bases as
 * WebGME's core claims to keep them. Each claim holds or is broken by a theorem that Lean accepts, and a table that
 * says otherwise than its theorem is refused.
 */
var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    projectStructure = require('../../src/common/projectStructure');

var LEAN_DIR = path.join(__dirname, '../../lean');

function guid(n) {
    return n.toString(16).padStart(32, '0');
}

// A root, the FCO, a library root, a model, an instance of the model inside it, and many plain nodes, so that the table
// is split into parts.
function healthy() {
    var entries = [
        {path: '', guid: guid(0xa1), parent: null, base: null, kind: 'root'},
        {path: '/1', guid: guid(0x05), parent: guid(0xa1), base: null, kind: 'fco'},
        {path: '/L', guid: guid(0x07), parent: guid(0xa1), base: null, kind: 'libraryRoot'},
        {path: '/2', guid: guid(0x99), parent: guid(0xa1), base: guid(0x05), kind: 'node'},
        {path: '/2/a', guid: guid(0x33), parent: guid(0x99), base: guid(0x05), kind: 'node'}
    ];
    for (var i = 0; i < 300; i += 1) {
        entries.push({path: '/2/x' + i, guid: guid(0x1000 + i * 7919), parent: guid(0x99), base: guid(0x33), kind: 'node'});
    }
    return entries;
}

function check(source) {
    var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'structure-'));
    var file = path.join(dir, 'Structure.lean');
    fs.writeFileSync(file, source);
    var run = spawnSync('lake', ['env', 'lean', file], {cwd: LEAN_DIR, encoding: 'utf8'});
    fs.rmSync(dir, {recursive: true});
    return run.stdout + run.stderr;
}

function verdicts(entries) {
    var program = projectStructure.program(entries);
    var results = projectStructure.results(program, check(program.source));
    var found = {};
    results.forEach(function (rule) {
        found[rule.name] = [rule.verdict].concat(rule.nodes);
    });
    return found;
}

describe('the structure of a project, checked before any rule', function () {
    this.timeout(120000);

    before(function () {
        var build = spawnSync('lake', ['build', 'WebGMELean.Structure'], {cwd: LEAN_DIR, encoding: 'utf8'});
        if (build.error || build.status !== 0) {
            this.skip();
        }
    });

    it('proves all four claims of a project in shape, the roots of libraries without a base among them', function () {
        assert.deepStrictEqual(verdicts(healthy()), {
            GuidsUnique: ['holds'], NoLoops: ['holds'], Containers: ['holds'], Bases: ['holds']
        });
    });

    it('names two nodes with one GUID, and leaves loops undecided', function () {
        var entries = healthy().concat([{path: '/3', guid: guid(0x33), parent: guid(0xa1), base: guid(0x05), kind: 'node'}]);
        assert.deepStrictEqual(verdicts(entries), {
            GuidsUnique: ['broken', '/2/a', '/3'], NoLoops: ['unknown'], Containers: ['holds'], Bases: ['holds']
        });
    });

    it('names a loop through a container and a base', function () {
        var entries = healthy().map(function (entry) {
            return entry.path === '/2' ? Object.assign({}, entry, {base: guid(0x33)}) : entry;
        });
        assert.deepStrictEqual(verdicts(entries), {
            GuidsUnique: ['holds'], NoLoops: ['broken', '/2/a', '/2'], Containers: ['holds'], Bases: ['holds']
        });
    });

    it('names a node without a container, one whose container and base are missing, and a second FCO', function () {
        var entries = healthy().concat([
            {path: '/4', guid: guid(0x44), parent: null, base: guid(0x05), kind: 'node'},
            {path: '/5', guid: guid(0x55), parent: guid(0xdead), base: guid(0xbeef), kind: 'node'},
            {path: '/6', guid: guid(0x66), parent: guid(0xa1), base: null, kind: 'fco'}
        ]);
        assert.deepStrictEqual(verdicts(entries), {
            GuidsUnique: ['holds'], NoLoops: ['holds'], Containers: ['broken', '/4', '/5'], Bases: ['broken', '/5', '/1', '/6']
        });
    });

    it('refuses a table that says otherwise than its theorem', function () {
        var program = projectStructure.program(healthy());
        // The model becomes an instance of a node inside it, in the table only.
        var changed = program.source.replace('⟨0x' + guid(0x99) + ', (some 0x' + guid(0xa1) + '), (some 0x' + guid(0x05) + ')',
            '⟨0x' + guid(0x99) + ', (some 0x' + guid(0xa1) + '), (some 0x' + guid(0x33) + ')');
        assert.notStrictEqual(changed, program.source);
        var results = projectStructure.results(program, check(changed));
        // One pass proves all four for a project in shape, so none is proved.
        assert.deepStrictEqual(results.map(function (rule) { return rule.verdict; }), ['unknown', 'unknown', 'unknown', 'unknown']);
    });

    it('does not count a theorem whose statement Lean could not read', function () {
        var program = projectStructure.program(healthy());
        // A misspelled claim: Lean adds the theorem anyway, and `#print axioms` names no axiom.
        var changed = program.source.replace(
            'theorem Structure_Bases : WebGMELean.Structure.Bases', 'theorem Structure_Bases : WebGMELean.Structure.Basis');
        assert.notStrictEqual(changed, program.source);
        var log = check(changed);
        assert.match(log, /'ProjectStructure.Structure_Bases' does not depend on any axioms/);
        assert.deepStrictEqual(projectStructure.results(program, log).map(function (rule) { return rule.verdict; }),
            ['holds', 'holds', 'holds', 'unknown']);
    });

    it('writes GUIDs as WebGME does, and refuses what is not one', function () {
        assert.strictEqual(projectStructure.guidText('0123456789ABCDEF0011223344556677'), '01234567-89ab-cdef-0011-223344556677');
        assert.throws(function () { projectStructure.guidHex('/a/b'); }, /not a GUID/);
    });
});
