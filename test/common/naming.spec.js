/*eslint-env node, mocha*/
/**
 * Names that are not plain Lean identifiers, end to end (docs/naming.md): concepts that share a
 * name across libraries and inside one library, attribute and pointer names with spaces, a Lean
 * keyword as an attribute. The path is the one CheckWithLean takes: language → keys → Lean types
 * → instances and constraints → Lean.
 */

var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawn = require('child_process').spawn,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    metaLanguage = require('../../src/common/metaLanguage');

function ref(pathOf, min, max) {
    return {path: pathOf, name: null, guid: null, min: min, max: max};
}

function concept(pathOf, name, fqn, guid, base, extra) {
    var result = {
        path: pathOf,
        guid: guid,
        name: name,
        fullyQualifiedName: fqn,
        isAbstract: false,
        base: base,
        mixins: [],
        attributes: {name: {type: 'string', own: base === null}},
        pointers: {},
        sets: {},
        children: null
    };
    Object.keys(extra || {}).forEach(function (key) {
        result[key] = extra[key];
    });
    return result;
}

// A host FCO, a library L with its own FCO, two Contexts (L and L.S), two Campaigns with the same
// fully qualified name, and a host container whose name has a space.
var language = {
    root: {path: '', name: 'ROOT'},
    byName: {},
    concepts: {
        '/1': concept('/1', 'FCO', 'FCO', 'cd891e7b-e2ea-e929-f6cd-9faf4f1fc045', null),
        '/L/1': concept('/L/1', 'FCO', 'L.FCO', '11111111-1111-1111-1111-111111111111', null),
        '/L/c': concept('/L/c', 'Context', 'L.Context', '22222222-2222-2222-2222-222222222222', '/L/1', {
            attributes: {'Status Summary': {type: 'string', own: true}}
        }),
        '/L/S/c': concept('/L/S/c', 'Context', 'L.S.Context', '33333333-3333-3333-3333-333333333333', '/L/1', {
            attributes: {end: {type: 'integer', own: true}}
        }),
        '/L/h': concept('/L/h', 'Hazard', 'L.Hazard', '44444444-4444-4444-4444-444444444444', '/L/1', {
            attributes: {'Result Quality (Percentage)': {type: 'string', own: true}},
            pointers: {'in context': {own: true, min: 0, max: 1, targets: [ref('/L/c', 0, 1)]}}
        }),
        '/L/m': concept('/L/m', 'Mitigation', 'L.Mitigation', '55555555-5555-5555-5555-555555555555', '/L/1', {
            sets: {Implementor: {own: true, min: 1, max: null, targets: [ref('/L/c', 0, null), ref('/L/S/c', 0, null)]}}
        }),
        '/L/7/I': concept('/L/7/I', 'Campaign', 'L.Campaign', '480cd197-ce39-a509-7eca-cb74d24d3e99', '/L/1'),
        '/L/g3': concept('/L/g3', 'Campaign', 'L.Campaign', '6da74923-dbce-c08d-da12-b8d40419f416', '/L/1'),
        '/A': concept('/A', 'Assurance Case', 'Assurance Case', '66666666-6666-6666-6666-666666666666', '/1', {
            children: {
                min: null,
                max: null,
                targets: [ref('/L/h', 1, null), ref('/L/m', 0, null), ref('/L/c', 0, null),
                    ref('/L/S/c', 0, null), ref('/L/7/I', 0, null), ref('/L/g3', 0, null)]
            }
        })
    }
};

function keyed() {
    return metaLanguage.withKeys(language);
}

function keyOf(metaPath) {
    return keyed().concepts[metaPath].key;
}

function chain(metaPath) {
    var concepts = keyed().concepts;
    var keys = [];
    var current = concepts[metaPath];
    while (current) {
        keys.push(current.key);
        current = current.base ? concepts[current.base] : (current.path === '/1' ? null : concepts['/1']);
    }
    return keys;
}

function node(id, metaPath, extra) {
    var result = {
        id: id,
        name: id.split('/').pop(),
        metaType: keyOf(metaPath),
        types: chain(metaPath),
        attributes: {},
        pointers: {},
        sets: {},
        children: []
    };
    Object.keys(extra || {}).forEach(function (key) {
        result[key] = extra[key];
    });
    return result;
}

function instances(status) {
    return [
        node('/a', '/A', {children: ['/a/h', '/a/c', '/a/s', '/a/m', '/a/k1', '/a/k2']}),
        node('/a/h', '/L/h', {
            attributes: {'Result Quality (Percentage)': '90'},
            pointers: {'in context': '/a/c'}
        }),
        node('/a/c', '/L/c', {attributes: {'Status Summary': status}}),
        node('/a/s', '/L/S/c', {attributes: {end: 3}}),
        node('/a/m', '/L/m', {sets: {Implementor: ['/a/c', '/a/s']}}),
        node('/a/k1', '/L/7/I'),
        node('/a/k2', '/L/g3')
    ];
}

function withoutHazardNodes(status) {
    var nodes = instances(status).filter(function (item) {
        return item.id !== '/a/h';
    });
    nodes[0].children = nodes[0].children.filter(function (id) {
        return id !== '/a/h';
    });
    return nodes;
}

var constraints = [
    'constraintset Safety for «Assurance Case»',
    'constraint ContextsHaveStatus [error]',
    'forall c in «L.Context»: c.«Status Summary» != ""',
    'constraint OneCampaignOfEachKind [error]',
    'count(«L.Campaign#480cd197») == 1 and count(«L.Campaign#6da74923») == 1'
].join('\n');

function program(status, withoutHazard) {
    var dsl = leanFix.generateDomainDSL({
        name: 'Naming',
        rootType: keyOf('/A'),
        nodes: leanCheck.metamodelNodes(keyed())
    });
    var types = {};
    dsl.typeDefinitions.forEach(function (type) {
        types[type.name] = type;
    });
    return leanCheck.buildProgram({
        domainSource: leanFix.generateLeanTypes(dsl),
        scopeType: keyOf('/A'),
        rootId: '/a',
        nodes: withoutHazard ? withoutHazardNodes(status) : instances(status),
        text: constraints,
        types: types
    });
}

function runLean(source) {
    var leanDir = path.join(__dirname, '../../lean');
    var filePath = path.join(os.tmpdir(), 'webgme-lean-naming-' + process.pid + '.lean');
    fs.writeFileSync(filePath, source);
    return new Promise(function (resolve) {
        var proc = spawn('lake', ['env', 'lean', filePath], {cwd: leanDir});
        var output = '';
        proc.stdout.on('data', function (chunk) { output += chunk; });
        proc.stderr.on('data', function (chunk) { output += chunk; });
        proc.on('error', function (err) { resolve({code: 127, output: err.message}); });
        proc.on('close', function (code) {
            fs.unlinkSync(filePath);
            resolve({code: code, output: output});
        });
    });
}

describe('naming (docs/naming.md)', function () {
    this.timeout(120000);

    it('gives every concept its key', function () {
        var concepts = keyed().concepts;
        var keys = {};
        Object.keys(concepts).forEach(function (metaPath) {
            keys[metaPath] = concepts[metaPath].key;
        });
        assert.deepStrictEqual(keys, {
            '/1': 'FCO',
            '/L/1': 'L.FCO',
            '/L/c': 'L.Context',
            '/L/S/c': 'L.S.Context',
            '/L/h': 'Hazard',
            '/L/m': 'Mitigation',
            '/L/7/I': 'L.Campaign#480cd197',
            '/L/g3': 'L.Campaign#6da74923',
            '/A': 'Assurance Case'
        });
    });

    it('writes quoted names into the generated Lean', function () {
        var source = program('ok').source;
        assert.match(source, /structure «L\.S\.Context» extends «L\.FCO» where\n {2}«end» : Int/);
        assert.match(source, /structure «L\.Context» extends «L\.FCO» where\n {2}«Status Summary» : String/);
        assert.match(source, /coe := «L\.Context»\.«toL\.FCO»/);
        assert.match(source, /\| «cL\.Campaign#480cd197»/);
        assert.match(source, /def «_Assurance Case_Hazard_child_cardinality»/);
        assert.match(source, /«in context» : Option «L\.Context»/);
    });

    it('is the same text however the META nodes are ordered', function () {
        var forward = program('ok').source;
        var reversed = {};
        Object.keys(language.concepts).reverse().forEach(function (metaPath) {
            reversed[metaPath] = language.concepts[metaPath];
        });
        var saved = language.concepts;
        language.concepts = reversed;
        try {
            assert.strictEqual(program('ok').source.split('\n').sort().join('\n'),
                forward.split('\n').sort().join('\n'));
        } finally {
            language.concepts = saved;
        }
    });

    it('is accepted by Lean when the constraints hold', function () {
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        return runLean(program('ok').source).then(function (result) {
            assert.strictEqual(result.code, 0, result.output);
        });
    });

    it('is rejected by Lean when a constraint over a quoted attribute fails', function () {
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        return runLean(program('').source).then(function (result) {
            assert.notStrictEqual(result.code, 0);
            assert.match(result.output, /ContextsHaveStatus/);
        });
    });
});

describe('naming in Lean diagnostics', function () {
    this.timeout(120000);

    it('names a failed META rule by its WebGME names', function () {
        if (!fs.existsSync(path.join(__dirname, '../../lean/lean-toolchain'))) {
            this.skip();
        }
        var built = program('ok', true);
        return runLean(built.source).then(function (result) {
            var report = leanCheck.diagnoseRun({
                source: built.source,
                text: constraints,
                nodes: withoutHazardNodes('ok'),
                rootId: '/a',
                ok: result.code === 0,
                log: result.output
            });
            var meta = report.failures.filter(function (failure) {
                return failure.kind === 'meta';
            });
            assert.notStrictEqual(result.code, 0);
            assert.deepStrictEqual(meta.map(function (failure) { return failure.name; }),
                ['_Assurance Case_Hazard_child_cardinality']);
            assert.match(meta[0].detail, /required number of Hazard children/);
            assert.deepStrictEqual(report.proved.sort(), ['ContextsHaveStatus', 'OneCampaignOfEachKind']);
        });
    });
});

describe('language server with keys', function () {
    var server = metaLanguage.createLanguageServer(language);

    it('offers keys, quoted where needed, after in', function () {
        var labels = server.getCompletions('forall c in ', {line: 0, character: 12}).map(function (item) {
            return item.label;
        });
        assert.ok(labels.indexOf('«L.Context»') !== -1, labels.join(', '));
        assert.ok(labels.indexOf('«L.S.Context»') !== -1, labels.join(', '));
        assert.ok(labels.indexOf('Hazard') !== -1, labels.join(', '));
        assert.ok(labels.indexOf('«Assurance Case»') !== -1, labels.join(', '));
    });

    it('offers quoted attribute names after a dot', function () {
        var text = 'forall c in «L.Context»: c.';
        var labels = server.getCompletions(text, {line: 0, character: text.length}).map(function (item) {
            return item.label;
        });
        assert.ok(labels.indexOf('«Status Summary»') !== -1, labels.join(', '));
    });

    it('accepts quoted names and points a bare shared name at its keys', function () {
        var ok = server.validate('forall c in «L.Context»: c.«Status Summary» != ""');
        var shared = server.validate('forall c in Context: true');
        assert.deepStrictEqual(ok, []);
        assert.strictEqual(shared.length, 1);
        assert.match(shared[0].message, /Write one of: «L\.Context», «L\.S\.Context»/);
    });
});
