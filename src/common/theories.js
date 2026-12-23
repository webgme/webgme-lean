/**
 * Theories: how the models of a language behave, and what follows for every model (docs/always.md). A theory is two files,
 * <Name>.json and <Name>.lean, in the folder `theories` of the app or in WEBGME_LEAN_THEORIES. They are read from the server only:
 * Lean code can do anything the server can, so it never comes from a project.
 * Used by the CheckWithLean plugin (RequireJS) and by leanDraft.js (Node).
 */
(function (root, factory) {
    if (typeof module === 'object' && module && module.exports) {
        module.exports = factory(require('fs'), require('path'), require('./constraintCheck'));
    } else if (typeof define === 'function' && define.amd) {
        define(['fs', 'path', './constraintCheck'], factory);
    }
}(this, function (fs, path, constraintCheck) {
    'use strict';

    // The app's own first; then those that come with webgme-lean (theories/), such as the runs of the StateChart seed.
    function folders() {
        return [process.env.WEBGME_LEAN_THEORIES, path.join(process.cwd(), 'theories'),
            path.join(process.cwd(), 'node_modules', 'webgme-lean', 'theories')]
            .filter(Boolean).filter(function (folder, index, list) { return list.indexOf(folder) === index; });
    }

    /**
     * The theories that the text names with `uses`, by name. One that does not exist is left out. With the kind of the project
     * (WebGME's project kind, usually the name of its seed), the folder of that name is searched first: `theories/<kind>/<Name>`.
     * Theories of different languages can then share a name.
     */
    function forText(text, kind) {
        var found = {};
        var names = [];
        try {
            names = constraintCheck.parseText(text).uses;
        } catch (err) {
            return found;       // Not valid text; the check itself says why.
        }
        var places = [];
        folders().forEach(function (folder) {
            if (typeof kind === 'string' && /^[A-Za-z][\w.-]*$/.test(kind)) {
                places.push(path.join(folder, kind));
            }
        });
        places = places.concat(folders());
        names.filter(function (name) { return /^[A-Za-z]\w*$/.test(name); }).forEach(function (name) {
            places.some(function (folder) {
                var file = path.join(folder, name);
                if (!fs.existsSync(file + '.json')) {
                    return false;
                }
                var about = JSON.parse(fs.readFileSync(file + '.json', 'utf8'));
                // Discrete runs are a start and a step concept: such a theory needs no Lean.
                var lean = fs.existsSync(file + '.lean');
                if (!lean && !(about.runs && about.runs.start && !about.quantities && !about.functions)) {
                    return false;
                }
                found[name] = Object.assign(about, {name: name, source: lean ? fs.readFileSync(file + '.lean', 'utf8') : ''});
                return true;
            });
        });
        return found;
    }

    return {forText: forText};
}));
