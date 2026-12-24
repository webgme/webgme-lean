/*eslint-env node, mocha*/
/** The rules of examples/statechart hold for its sample model. */
var assert = require('assert'),
    fs = require('fs'),
    os = require('os'),
    path = require('path'),
    spawnSync = require('child_process').spawnSync,
    leanFix = require('../../src/common/leanFix'),
    leanCheck = require('./guids')(require('../../src/common/leanCheck')),
    theories = require('../../src/common/theories');

describe('examples/statechart', function () {
    this.timeout(120000);

    it('holds for the sample model', function () {
        var folder = path.join(__dirname, '../../examples/statechart');
        var metamodel = JSON.parse(fs.readFileSync(path.join(folder, 'metamodel.json'), 'utf8'));
        var model = JSON.parse(fs.readFileSync(path.join(folder, 'sample-model.json'), 'utf8'));
        var dsl = leanFix.generateDomainDSL(metamodel);
        var types = {};
        dsl.typeDefinitions.forEach(function (type) { types[type.name] = type; });
        var text = fs.readFileSync(path.join(folder, 'constraints.wgl'), 'utf8');
        var saved = process.env.WEBGME_LEAN_THEORIES;
        process.env.WEBGME_LEAN_THEORIES = path.join(__dirname, '../../theories');
        var given = theories.forText(text, 'StateChart');
        if (saved === undefined) {
            delete process.env.WEBGME_LEAN_THEORIES;
        } else {
            process.env.WEBGME_LEAN_THEORIES = saved;
        }
        var program = leanCheck.buildProgram({domainSource: leanFix.generateLeanTypes(dsl), scopeType: 'StateChart', rootId: model.root,
            nodes: model.nodes, text: text, types: types, theories: given});
        var file = path.join(os.tmpdir(), 'webgme-lean-example-' + process.pid + '.lean');
        assert.strictEqual(program.ok, true, program.error);
        fs.writeFileSync(file, program.source);
        var lean = spawnSync('lake', ['env', 'lean', file], {cwd: path.join(__dirname, '../../lean'), encoding: 'utf8'});
        fs.unlinkSync(file);
        assert.strictEqual(lean.status, 0, lean.stdout + lean.stderr);
    });
});
