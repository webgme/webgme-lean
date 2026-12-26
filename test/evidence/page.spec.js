/*eslint-env node, mocha*/

// The page's scripts are not run by the other tests; at least they must parse.
describe('evidence page scripts', function () {
    var fs = require('fs'),
        path = require('path'),
        vm = require('vm'),
        folder = path.join(__dirname, '../../src/evidence/public');

    fs.readdirSync(folder).filter(function (name) { return name.endsWith('.js'); }).forEach(function (name) {
        it(name + ' parses', function () {
            new vm.Script(fs.readFileSync(path.join(folder, name), 'utf8'), {filename: name});
        });
    });
});
