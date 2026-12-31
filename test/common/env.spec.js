/*eslint-env node, mocha*/
/**
 * webgme-lean reads no environment variable named WEBGME_...: a server whose configuration follows webgme-cli's template
 * reads every such variable as a setting (WEBGME_server_port is config.server.port) and refuses to start on one it does
 * not know. WEBGME_LEAN_THEORIES and WEBGME_LEAN_DIR were such variables; they are gone, and so is the need for them
 * (src/common/leanRun.js, src/common/theories.js).
 */
'use strict';

var assert = require('assert');
var fs = require('fs');
var path = require('path');

describe('environment variables', function () {
    var root = path.join(__dirname, '../..');

    function sources(folder) {
        return fs.readdirSync(folder, {withFileTypes: true}).reduce(function (found, entry) {
            var file = path.join(folder, entry.name);
            if (entry.isDirectory()) {
                return found.concat(sources(file));
            }
            return /[.](js|ts)$/.test(entry.name) ? found.concat([file]) : found;
        }, []);
    }

    it('are not named WEBGME_..., which WebGME takes for settings', function () {
        var named = [];
        sources(path.join(root, 'src')).forEach(function (file) {
            (fs.readFileSync(file, 'utf8').match(/process\.env\.WEBGME\w+/g) || []).forEach(function (use) {
                named.push(path.relative(root, file) + ': ' + use);
            });
        });
        assert.deepStrictEqual(named, []);
    });
});
