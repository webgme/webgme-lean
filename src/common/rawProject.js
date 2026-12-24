/*globals define*/
/*eslint-env node*/
/**
 * A second reader of a WebGME project (research/translation-check/plan.md, Task 4). It reads the project as WebGME
 * exports it (`storageUtils.getProjectJson`, or the `project.json` of a `.webgmex` file): the stored objects by hash,
 * from the root hash. It does not use WebGME's core, which builds `model.json`, so a mistake in either reading shows
 * up as a difference between the two. It follows the storage format as the core reads it:
 *
 * - A node's data holds its attributes (`atr`), its relations (`ovr`) and its children by relid, each a hash or
 *   inline. A node that an instance inherits and never changed has no data of its own.
 * - A relation is stored at an ancestor of its source, keyed by the paths of source and target relative to it
 *   (`ovr[source][name] = target`). Large ones are split into shards (`ovr.sharded`). A target under `_nullptr` is
 *   null.
 * - A node with a `base` relation is an instance of that node; a child that its base has is inherited, and its base is
 *   that child of the base. Attributes, relations, sets and children come from the node, then its bases. A relation
 *   that a base has inside itself leads, in the instance, to the corresponding node inside the instance.
 * - Sets: `_sets.ovr['']` names them (but `_mixins`, the mixins of a concept); `_sets[name][relid]` are members, whose
 *   `member` relation leads to the member.
 * - META nodes are the members of the root's `MetaAspectSet`.
 * - A node's GUID is not stored. It is its relid as a number, its `_relguid` attribute (from its bases if it has none of
 *   its own) and its container's GUID, combined by exclusive or, 16 bits at a time; the root's container counts as 0.
 *
 * This is a test, not a proof: two readings that agree are less likely to be both wrong.
 */
(function (factory) {
    if (typeof define === 'function' && define.amd) {
        define([], factory);
    } else if (typeof module === 'object' && module.exports) {
        module.exports = factory();
    }
}(function () {
    'use strict';

    var RELID = /^(?!(?:atr|reg|ovr)$)-?[0-9qwertyuiopasdfghjklzxcvbnmQWERTYUIOPASDFGHJKLZXCVBNM]+$/;
    var RELID_POOL = '0123456789qwertyuiopasdfghjklzxcvbnmQWERTYUIOPASDFGHJKLZXCVBNM';
    var ZERO = '00000000000000000000000000000000';

    // The relid as a number in base 62, in hex, filled up with zeros on the right to 32 digits. As in WebGME, with the
    // precision of a JavaScript number.
    function relidHex(relid) {
        var number = 0;
        if (typeof relid !== 'string' || !RELID.test(relid)) {
            return ZERO;
        }
        relid.split('').forEach(function (character) {
            if (character !== '-') {
                number = number * RELID_POOL.length + RELID_POOL.indexOf(character);
            }
        });
        return (number.toString(16) + ZERO).substr(0, 32);
    }

    function xorHex(a, b) {
        var out = '';
        for (var i = 0; i < 32; i += 4) {
            out += ('0000' + (parseInt(a.substr(i, 4), 16) ^ parseInt(b.substr(i, 4), 16)).toString(16)).slice(-4);
        }
        return out;
    }
    var HASH = /^#[0-9a-f]{40}$/;

    function own(object, key) {
        return object !== null && typeof object === 'object' && Object.prototype.hasOwnProperty.call(object, key);
    }

    /** The project, read from its stored objects. */
    function Project(json) {
        var objects = {};
        (json.objects || []).forEach(function (object) {
            objects[object._id] = object;
        });
        this.objects = objects;
        this.cache = {};
        this.root = this.makeNode(null, '', this.resolve(json.rootHash));
        this.root.base = null;
        var self = this;
        this.metaPaths = {};
        this.memberPaths(this.root, 'MetaAspectSet').forEach(function (memberPath) {
            self.metaPaths[memberPath] = true;
        });
    }

    Project.prototype.resolve = function (value) {
        if (typeof value === 'string' && HASH.test(value)) {
            if (!own(this.objects, value)) {
                throw new Error('The exported project lacks the object ' + value + '.');
            }
            return this.objects[value];
        }
        return value !== null && typeof value === 'object' ? value : {};
    };

    Project.prototype.makeNode = function (parent, relid, data) {
        return {parent: parent, relid: relid, path: parent ? parent.path + '/' + relid : '', data: data || {}, base: undefined};
    };

    // The relations stored at a node, from source path to {name: target}; shards merged as the core reads them.
    Project.prototype.overlays = function (node) {
        var ovr = this.resolve(node.data.ovr);
        var self = this;
        var items;
        if (ovr.sharded !== true) {
            return function (source) { return own(ovr, source) ? ovr[source] : null; };
        }
        items = Object.keys(ovr).filter(function (key) {
            return typeof ovr[key] === 'string' && HASH.test(ovr[key]);
        }).map(function (key) {
            return self.resolve(ovr[key]).items || {};
        });
        return function (source) {
            for (var i = 0; i < items.length; i += 1) {
                if (own(items[i], source)) {
                    return items[i][source];
                }
            }
            return null;
        };
    };

    // A relation stored at the node or an ancestor: a path, null, or undefined when there is none.
    Project.prototype.ownRelation = function (node, source, name) {
        var target;
        while (node) {
            var entry = this.overlays(node)(source);
            if (entry && typeof entry[name] === 'string') {
                target = node.path + entry[name];
                return target.indexOf('_nullptr') !== -1 ? null : target;
            }
            source = '/' + node.relid + source;
            node = node.parent;
        }
        return undefined;
    };

    Project.prototype.isInherited = function (node) {
        return !!(node.parent && node.base && node.parent.base && node.base.parent &&
            node.base.parent.path === node.parent.base.path);
    };

    // A relation, inherited from the bases; one inside a base leads to the same place inside the instance.
    Project.prototype.relation = function (node, source, name) {
        var target;
        var top;
        if (!node) {
            return undefined;
        }
        target = this.ownRelation(node, source, name);
        if (target !== undefined) {
            return target;
        }
        target = this.relation(node.base, source, name);
        if (typeof target !== 'string') {
            return target;
        }
        top = node;
        while (this.isInherited(top)) {
            top = top.parent;
        }
        if (top.base && (target === top.base.path || target.indexOf(top.base.path + '/') === 0)) {
            return top.path + target.slice(top.base.path.length);
        }
        return target;
    };

    Project.prototype.childRelids = function (node) {
        var seen = {};
        var relids = [];
        for (var current = node; current; current = current.base) {
            Object.keys(current.data).forEach(function (key) {
                if (RELID.test(key) && !seen[key]) {
                    seen[key] = true;
                    relids.push(key);
                }
            });
        }
        return relids;
    };

    Project.prototype.child = function (node, relid) {
        var key = node.path + '/' + relid;
        var child;
        var basePath;
        if (own(this.cache, key)) {
            return this.cache[key];
        }
        child = this.makeNode(node, relid, own(node.data, relid) ? this.resolve(node.data[relid]) : null);
        this.cache[key] = child;
        if (node.base && this.childRelids(node.base).indexOf(relid) !== -1) {
            child.base = this.child(node.base, relid);
        } else if (!own(node.data, relid)) {
            this.cache[key] = null;
            return null;
        } else {
            basePath = this.ownRelation(child, '', 'base');
            if (basePath === undefined) {
                // The core drops a node that has neither a base nor null as its base.
                this.cache[key] = null;
                return null;
            }
            child.base = basePath ? this.byPath(basePath) : null;
        }
        return child;
    };

    Project.prototype.byPath = function (path) {
        var node = this.root;
        path.split('/').slice(1).forEach(function (relid) {
            node = node && this.child(node, relid);
        }, this);
        return node;
    };

    Project.prototype.attributes = function (node) {
        var found = {};
        for (var current = node; current; current = current.base) {
            var atr = this.resolve(current.data.atr);
            Object.keys(atr).forEach(function (name) {
                if (name && name.charAt(0) !== '_' && !own(found, name)) {
                    found[name] = atr[name];
                }
            });
        }
        return found;
    };

    // Pointer names stored at a node or its ancestors, for this node.
    Project.prototype.ownRelationNames = function (node, source) {
        var names = [];
        while (node) {
            var entry = this.overlays(node)(source);
            Object.keys(entry || {}).forEach(function (name) {
                if (name !== '_mutable' && !/-inv$/.test(name) && names.indexOf(name) === -1) {
                    names.push(name);
                }
            });
            source = '/' + node.relid + source;
            node = node.parent;
        }
        return names;
    };

    Project.prototype.pointers = function (node) {
        var found = {};
        var names = [];
        for (var current = node; current; current = current.base) {
            this.ownRelationNames(current, '').forEach(function (name) {
                if (names.indexOf(name) === -1) {
                    names.push(name);
                }
            });
        }
        names.forEach(function (name) {
            if (name !== 'base') {
                found[name] = this.relation(node, '', name);
            }
        }, this);
        return found;
    };

    Project.prototype.setNames = function (node) {
        var names = [];
        for (var current = node; current; current = current.base) {
            var sets = this.resolve(current.data._sets);
            var declared = this.resolve(sets.ovr)[''] || {};
            Object.keys(declared).forEach(function (name) {
                // `_mixins` holds a concept's mixins, which WebGME does not list as a set.
                if (name !== '_mutable' && name !== '_mixins' && names.indexOf(name) === -1) {
                    names.push(name);
                }
            });
        }
        return names;
    };

    Project.prototype.memberPaths = function (node, setName) {
        var relids = [];
        var paths = [];
        var current;
        for (current = node; current; current = current.base) {
            var set = this.resolve(this.resolve(current.data._sets)[setName]);
            Object.keys(set).forEach(function (key) {
                if (RELID.test(key) && relids.indexOf(key) === -1) {
                    relids.push(key);
                }
            });
        }
        relids.forEach(function (relid) {
            var source = '/_sets/' + setName + '/' + relid;
            var found;
            for (current = node; current; current = current.base) {
                var path = this.relation(current, source, 'member');
                if (path !== undefined) {
                    found = path;
                    // A member that is the container itself is read again from the base, as the core does.
                    if (path !== current.path.substring(0, current.path.indexOf('/_'))) {
                        break;
                    }
                }
            }
            if (found !== undefined && paths.indexOf(found) === -1) {
                paths.push(found);
            }
        }, this);
        return paths;
    };

    // The `_relguid` attribute, from the node or its bases.
    Project.prototype.relguid = function (node) {
        for (var current = node; current; current = current.base) {
            var atr = this.resolve(current.data.atr);
            if (typeof atr._relguid === 'string') {
                return (atr._relguid.replace(/-/g, '').toLowerCase() + ZERO).substr(0, 32);
            }
        }
        return ZERO;
    };

    /** The node's GUID, as WebGME writes it. */
    Project.prototype.guid = function (node) {
        var hex;
        if (!node.guidHex) {
            node.guidHex = xorHex(xorHex(node.parent ? relidHex(node.relid) : ZERO, this.relguid(node)),
                node.parent ? this.guid(node.parent).replace(/-/g, '') : ZERO);
        }
        hex = node.guidHex;
        return hex.substr(0, 8) + '-' + hex.substr(8, 4) + '-' + hex.substr(12, 4) + '-' + hex.substr(16, 4) + '-' + hex.substr(20);
    };

    Project.prototype.isMeta = function (node) {
        return own(this.metaPaths, node.path);
    };

    /**
     * The nodes of the subtree at `at`, described as the plugin describes them for `model.json` (id, guid, name, metaType,
     * attributes, pointers, sets, children), META nodes left out. `keys` gives the concept key of each META node path.
     */
    Project.prototype.describe = function (at, keys) {
        var start = this.byPath(at);
        var described = [];
        var queue = start ? [start] : [];
        var self = this;
        while (queue.length) {
            var node = queue.shift();
            var children = this.childRelids(node).map(function (relid) { return self.child(node, relid); }).filter(Boolean);
            queue.push.apply(queue, children);
            if (this.isMeta(node)) {
                continue;
            }
            var metaType = '';
            for (var current = node; current; current = current.base) {
                if (this.isMeta(current) && keys[current.path]) {
                    metaType = keys[current.path];
                    break;
                }
            }
            var attributes = this.attributes(node);
            var sets = {};
            this.setNames(node).forEach(function (name) {
                sets[name] = self.memberPaths(node, name);
            });
            described.push({
                id: node.path, guid: this.guid(node), name: attributes.name || '', metaType: metaType, attributes: attributes,
                pointers: this.pointers(node), sets: sets,
                children: children.filter(function (child) { return !self.isMeta(child); }).map(function (child) { return child.path; })
            });
        }
        return described;
    };

    function same(a, b) {
        return JSON.stringify(a) === JSON.stringify(b);
    }

    function sorted(list) {
        return (list || []).slice().sort();
    }

    function sortedKeys(object) {
        var copy = {};
        Object.keys(object || {}).sort().forEach(function (key) {
            copy[key] = object[key];
        });
        return copy;
    }

    /**
     * Where two descriptions of the same nodes differ, at most `limit` lines. Children and members are compared as
     * sets: their order is not part of what WebGME stores.
     */
    function compare(described, independent, limit) {
        var differences = [];
        var byId = {};
        limit = limit || 20;
        function differ(text) {
            if (differences.length < limit) {
                differences.push(text);
            }
        }
        independent.forEach(function (record) {
            byId[record.id] = record;
        });
        described.forEach(function (record) {
            var other = byId[record.id];
            if (!other) {
                differ(record.id + ': not found by the second reader');
                return;
            }
            delete byId[record.id];
            if (record.guid !== undefined && record.guid !== other.guid) {
                differ(record.id + ': GUID ' + record.guid + ' / ' + other.guid);
            }
            if (record.metaType !== other.metaType) {
                differ(record.id + ': concept ' + record.metaType + ' / ' + other.metaType);
            }
            if (!same(sortedKeys(record.attributes), sortedKeys(other.attributes))) {
                differ(record.id + ': attributes ' + JSON.stringify(sortedKeys(record.attributes)) + ' / ' +
                    JSON.stringify(sortedKeys(other.attributes)));
            }
            if (!same(sortedKeys(record.pointers), sortedKeys(other.pointers))) {
                differ(record.id + ': pointers ' + JSON.stringify(sortedKeys(record.pointers)) + ' / ' +
                    JSON.stringify(sortedKeys(other.pointers)));
            }
            var setNames = sorted(Object.keys(record.sets || {}));
            if (!same(setNames, sorted(Object.keys(other.sets || {}))) || setNames.some(function (name) {
                return !same(sorted(record.sets[name]), sorted(other.sets[name]));
            })) {
                differ(record.id + ': sets ' + JSON.stringify(record.sets) + ' / ' + JSON.stringify(other.sets));
            }
            if (!same(sorted(record.children), sorted(other.children))) {
                differ(record.id + ': children ' + JSON.stringify(sorted(record.children)) + ' / ' +
                    JSON.stringify(sorted(other.children)));
            }
        });
        Object.keys(byId).forEach(function (id) {
            differ(id + ': found only by the second reader');
        });
        return differences;
    }

    return {
        /** Reads a project as WebGME exports it. */
        read: function (json) {
            return new Project(json);
        },
        compare: compare
    };
}));
