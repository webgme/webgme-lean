/*eslint-env node*/
/**
 * Test models are written by hand, with paths and no GUIDs. This gives every path a GUID made from the path, in the
 * nodes (`guid`) and for the paths outside them (`guids`), as the plugin does from WebGME's core.
 */
'use strict';

var crypto = require('crypto');

function guidOf(nodePath) {
    var hex = crypto.createHash('sha256').update('test:' + nodePath).digest('hex');
    return hex.substr(0, 8) + '-' + hex.substr(8, 4) + '-' + hex.substr(12, 4) + '-' + hex.substr(16, 4) + '-' + hex.substr(20, 12);
}

function fill(options) {
    var guids = {};
    function note(nodePath) {
        if (typeof nodePath !== 'string') {
            return;
        }
        // The path and every container on the way up.
        for (var at = nodePath; ; at = at.substring(0, at.lastIndexOf('/'))) {
            guids[at] = guids[at] || guidOf(at);
            if (at === '' || at.lastIndexOf('/') === -1) {
                break;
            }
        }
    }
    if (!options || !options.nodes) {
        return options;
    }
    note(options.rootId);
    options.nodes.forEach(function (node) {
        node.guid = node.guid || guidOf(node.id);
        guids[node.id] = node.guid;
        note(node.id);
        (node.children || []).forEach(note);
        Object.keys(node.pointers || {}).forEach(function (name) {
            note(node.pointers[name]);
        });
        Object.keys(node.sets || {}).forEach(function (name) {
            (node.sets[name] || []).forEach(note);
        });
    });
    return Object.assign({}, options, {guids: Object.assign(guids, options.guids)});
}

/** leanCheck, with GUIDs added to what is given to it. */
module.exports = function (leanCheck) {
    return Object.assign({}, leanCheck, {
        buildProgram: function (options) {
            return leanCheck.buildProgram(fill(options));
        },
        invalidRules: function (options, program, log) {
            return leanCheck.invalidRules(fill(options), program, log);
        }
    });
};
module.exports.guidOf = guidOf;
module.exports.fill = fill;
