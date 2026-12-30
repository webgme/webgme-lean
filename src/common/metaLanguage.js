'use strict';

/**
 * Builds a constraint language server from a WebGME project's META.
 *
 * Concepts are keyed by node path. `guid` is stored beside the path so a
 * later rename of the meta node can be applied to existing constraints
 * without treating the name as the identity.
 */

// Set by the module loader at the bottom of this file.
var leanFix;

// A name in the dialect: plain, or any text in «» (docs/naming.md). ID_TYPING also matches a
// quoted name that is still being typed.
var ID = '(?:[A-Za-z_]\\w*|«[^»\\n]*»)';
var ID_TYPING = '(?:[A-Za-z_]\\w*|«[^»\\n]*»?)';

function idRe(source, flags) {
    return new RegExp(source.replace(/ID_TYPING/g, ID_TYPING).replace(/\bID\b/g, ID), flags);
}

/** The name a dialect identifier stands for: the text inside «», or the identifier. */
function unquote(word) {
    var text = String(word || '');
    if (text.charAt(0) === '«') {
        text = text.slice(1);
        if (text.charAt(text.length - 1) === '»') {
            text = text.slice(0, -1);
        }
    }
    return text;
}

/** How a name is written in the dialect and in Lean: plain if it can be, «name» otherwise. */
function spell(name) {
    return leanFix.leanAtom(name);
}

var KEYWORDS = [
    {label: 'forall', detail: 'Universal quantifier', documentation: 'forall <var> in <Type> [where <cond>]: <body>'},
    {label: 'exists', detail: 'Existential quantifier', documentation: 'exists <var> in <Type> [where <cond>]: <body>'},
    {label: 'one', detail: 'Exactly one', documentation: 'one <var> in <Type> [where <cond>]: <body> holds for exactly one'},
    {label: 'in', detail: 'Membership', documentation: 'Used with forall/exists to iterate over a type'},
    {label: 'where', detail: 'Filter', documentation: 'Optional filter on a quantifier'},
    {label: 'implies', detail: 'Implication', documentation: 'A implies B'},
    {label: 'and', detail: 'Conjunction', documentation: 'Both sides must hold'},
    {label: 'or', detail: 'Disjunction', documentation: 'Either side must hold'},
    {label: 'not', detail: 'Negation', documentation: 'Negates the following condition'},
    {label: 'true', detail: 'Boolean literal', documentation: 'Boolean true'},
    {label: 'false', detail: 'Boolean literal', documentation: 'Boolean false'},
    {label: 'null', detail: 'Null literal', documentation: 'Absence of a value'},
    {label: 'constraintset', detail: 'Constraint set', documentation: 'constraintset <Name> for <Type>'},
    {label: 'constraint', detail: 'Constraint', documentation: 'constraint <Name> [error|warning|info]'}
];

var FUNCTIONS = [
    {label: 'count', detail: 'Count elements', documentation: 'count(collection)'},
    {label: 'isEmpty', detail: 'Empty check', documentation: 'isEmpty(collection)'},
    {label: 'unique', detail: 'Uniqueness', documentation: 'unique(collection, attribute)'},
    {label: 'descendants', detail: 'Every node of a concept below the scope',
        documentation: 'descendants(Concept): every Concept anywhere below the checked model, not only its ' +
            'children. descendants(Concept, m): every Concept below m'},
    {label: 'supported', detail: 'Ends in evidence',
        documentation: 'supported(node, Connection, Evidence, Reference->pointer): something is given in support of ' +
            'the node, and all of it ends in Evidence, without circles. Connections lead from src to dst. The ' +
            'last part is optional: a Reference stands for the node its pointer names.'}
];

var NAVIGATION = ['children', 'parent'];

// A bound the META does not set is null. WebGME writes it as -1, and some older projects as text.
function cardinality(value) {
    var bound = value === null || value === '' ? NaN : Number(value);
    return bound >= 0 ? bound : null;
}

function copyMeta(value) {
    if (!value || typeof value !== 'object') {
        return {};
    }
    return JSON.parse(JSON.stringify(value));
}

function conceptRef(core, metaNodes, targetPath, rule) {
    var target = metaNodes[targetPath];
    return {
        path: targetPath,
        name: target ? core.getAttribute(target, 'name') : null,
        guid: target ? core.getGuid(target) : null,
        min: cardinality(rule && rule.min),
        max: cardinality(rule && rule.max)
    };
}

function targetsFromRule(core, metaNodes, rule) {
    if (!rule) {
        return [];
    }
    return Object.keys(rule)
        .filter(function (key) {
            return key.charAt(0) === '/';
        })
        .map(function (targetPath) {
            return conceptRef(core, metaNodes, targetPath, rule[targetPath]);
        });
}

function relationDef(core, metaNodes, node, name, ownNames) {
    var rule = core.getPointerMeta(node, name) || {};
    return {
        own: !!ownNames[name],
        min: cardinality(rule.min),
        max: cardinality(rule.max),
        targets: targetsFromRule(core, metaNodes, rule)
    };
}

/**
 * @param {object} core - WebGME core of the loaded commit
 * @param {object} node - any node in that commit; META is taken from its root
 * @return {object} language definition the language server is built from
 */
function buildLanguage(core, node) {
    var metaNodes = core.getAllMetaNodes(node);
    var root = core.getRoot(node);
    var concepts = {};
    var byName = {};
    var byGuid = {};

    Object.keys(metaNodes).forEach(function (metaPath) {
        var metaNode = metaNodes[metaPath];
        var base = core.getBase(metaNode);
        var ownAttributes = {};
        var ownPointers = {};
        var ownSets = {};
        var attributes = {};
        var pointers = {};
        var sets = {};
        var childrenRule;
        var children = null;
        var concept;

        core.getOwnValidAttributeNames(metaNode).forEach(function (name) {
            ownAttributes[name] = true;
        });
        core.getOwnValidPointerNames(metaNode).forEach(function (name) {
            ownPointers[name] = true;
        });
        core.getOwnValidSetNames(metaNode).forEach(function (name) {
            ownSets[name] = true;
        });

        core.getValidAttributeNames(metaNode).forEach(function (name) {
            var meta = copyMeta(core.getAttributeMeta(metaNode, name));
            meta.own = !!ownAttributes[name];
            attributes[name] = meta;
        });

        core.getValidPointerNames(metaNode).forEach(function (name) {
            if (name === 'base') {
                return;
            }
            pointers[name] = relationDef(core, metaNodes, metaNode, name, ownPointers);
        });

        core.getValidSetNames(metaNode).forEach(function (name) {
            if (pointers[name]) {
                return;
            }
            sets[name] = relationDef(core, metaNodes, metaNode, name, ownSets);
        });

        childrenRule = core.getChildrenMeta(metaNode);
        if (childrenRule) {
            children = {
                min: cardinality(childrenRule.min),
                max: cardinality(childrenRule.max),
                targets: targetsFromRule(core, metaNodes, childrenRule)
            };
        }

        concept = {
            path: metaPath,
            guid: core.getGuid(metaNode),
            name: core.getAttribute(metaNode, 'name'),
            fullyQualifiedName: core.getFullyQualifiedName(metaNode),
            key: null,
            isAbstract: core.isAbstract(metaNode) === true,
            base: base ? core.getPath(base) : null,
            mixins: core.getMixinPaths(metaNode).map(function (mixinPath) {
                var mixinNode = metaNodes[mixinPath];
                return {
                    path: mixinPath,
                    name: mixinNode ? core.getAttribute(mixinNode, 'name') : null,
                    guid: mixinNode ? core.getGuid(mixinNode) : null
                };
            }),
            attributes: attributes,
            pointers: pointers,
            sets: sets,
            children: children
        };

        concepts[metaPath] = concept;
        if (!byName[concept.name]) {
            byName[concept.name] = [];
        }
        byName[concept.name].push(metaPath);
        if (concept.guid) {
            byGuid[concept.guid] = metaPath;
        }
    });

    assignKeys(concepts);

    return {
        root: {
            path: core.getPath(root),
            name: core.getAttribute(root, 'name') || null
        },
        concepts: concepts,
        byName: byName,
        byKey: byKeyOf(concepts),
        byGuid: byGuid
    };
}

/**
 * Sets `key` on every concept and on every reference to one (base is a path; mixins and
 * relation targets carry their own `key`). Keys follow docs/naming.md: the name, or the fully
 * qualified name when the name is shared, or that plus `#` and a GUID prefix.
 */
function assignKeys(concepts) {
    var keys = leanFix.conceptKeys(Object.keys(concepts).map(function (metaPath) {
        var concept = concepts[metaPath];
        return {
            path: metaPath,
            name: concept.name,
            fullyQualifiedName: concept.fullyQualifiedName,
            guid: concept.guid
        };
    }));
    function keyOf(ref) {
        ref.key = keys.get(ref.path) || null;
    }
    Object.keys(concepts).forEach(function (metaPath) {
        var concept = concepts[metaPath];
        concept.key = keys.get(metaPath);
        concept.mixins.forEach(keyOf);
        [concept.pointers, concept.sets].forEach(function (relations) {
            Object.keys(relations).forEach(function (name) {
                relations[name].targets.forEach(keyOf);
            });
        });
        if (concept.children) {
            concept.children.targets.forEach(keyOf);
        }
    });
}

/**
 * A language saved before concepts had keys (or written by hand) gets them here, on a copy.
 * Without a fully qualified name, the name stands in for it.
 */
function withKeys(language) {
    var concepts = language && language.concepts || {};
    var missing = Object.keys(concepts).some(function (metaPath) {
        return !concepts[metaPath].key;
    });
    var copy;
    if (!missing && language.byKey) {
        return language;
    }
    copy = JSON.parse(JSON.stringify(language));
    Object.keys(copy.concepts).forEach(function (metaPath) {
        var concept = copy.concepts[metaPath];
        concept.path = concept.path || metaPath;
        concept.mixins = concept.mixins || [];
        concept.pointers = concept.pointers || {};
        concept.sets = concept.sets || {};
        concept.attributes = concept.attributes || {};
    });
    assignKeys(copy.concepts);
    copy.byKey = byKeyOf(copy.concepts);
    copy.byName = {};
    Object.keys(copy.concepts).forEach(function (metaPath) {
        var name = copy.concepts[metaPath].name;
        copy.byName[name] = (copy.byName[name] || []).concat([metaPath]);
    });
    return copy;
}

function byKeyOf(concepts) {
    var byKey = {};
    Object.keys(concepts).forEach(function (metaPath) {
        byKey[concepts[metaPath].key] = metaPath;
    });
    return byKey;
}

function cardText(min, max) {
    return (min === null || min === undefined ? '*' : String(min)) + '..' +
        (max === null || max === undefined ? '*' : String(max));
}

function targetText(targets) {
    if (!targets || targets.length === 0) {
        return 'any';
    }
    return targets.map(function (target) {
        return (target.key || target.name || target.path) + ' [' + cardText(target.min, target.max) + ']';
    }).join(', ');
}

function memberItems(concept, namespace) {
    var items = [];
    if (namespace === 'attribute') {
        Object.keys(concept.attributes).forEach(function (name) {
            var attr = concept.attributes[name];
            items.push({
                label: spell(name),
                kind: 'property',
                detail: concept.key + ' ' + (attr.type || 'attribute') + (attr.own ? '' : ' (inherited)'),
                documentation: 'Attribute of ' + concept.name + '. Access with \'.\'.'
            });
        });
        NAVIGATION.forEach(function (name) {
            items.push({
                label: name,
                kind: 'property',
                detail: concept.name + ' navigation',
                documentation: 'Structural navigation. Access with \'.\'.'
            });
        });
    } else if (namespace === 'pointer') {
        Object.keys(concept.pointers).forEach(function (name) {
            var pointer = concept.pointers[name];
            items.push({
                label: spell(name),
                kind: 'property',
                detail: concept.key + ' pointer to ' + targetText(pointer.targets) +
                    ' [' + cardText(pointer.min, pointer.max) + ']',
                documentation: 'Pointer of ' + concept.name + '. Access with \'->\'.'
            });
        });
    } else {
        Object.keys(concept.sets).forEach(function (name) {
            var set = concept.sets[name];
            items.push({
                label: spell(name),
                kind: 'property',
                detail: concept.key + ' set of ' + targetText(set.targets) +
                    ' [' + cardText(set.min, set.max) + ']',
                documentation: 'Set of ' + concept.name + '. Access with \'[]\'.'
            });
        });
    }
    return items;
}

function hasMember(concept, namespace, name) {
    if (namespace === 'attribute') {
        return NAVIGATION.indexOf(name) !== -1 || !!concept.attributes[name];
    }
    if (namespace === 'pointer') {
        return !!concept.pointers[name];
    }
    return !!concept.sets[name];
}

function memberDetail(concept, namespace, name) {
    var items = memberItems(concept, namespace);
    var i;
    for (i = 0; i < items.length; i += 1) {
        if (items[i].label === spell(name)) {
            return items[i].detail;
        }
    }
    return null;
}

function otherNamespaces(concept, name, namespace) {
    var found = [];
    if (namespace !== 'attribute' && concept.attributes[name]) {
        found.push('attribute');
    }
    if (namespace !== 'pointer' && concept.pointers[name]) {
        found.push('pointer');
    }
    if (namespace !== 'set' && concept.sets[name]) {
        found.push('set');
    }
    return found;
}

function namespacePhrase(kind) {
    if (kind === 'pointer') {
        return 'a pointer';
    }
    if (kind === 'set') {
        return 'a set';
    }
    return 'an attribute';
}

function syntaxHint(kind) {
    if (kind === 'pointer') {
        return '->';
    }
    if (kind === 'set') {
        return '[]';
    }
    return '.';
}

function conceptDocumentation(language, concept) {
    var lines = [spell(concept.key) + (concept.isAbstract ? ' (abstract)' : '')];
    if (concept.key !== concept.name) {
        lines.push('META name: ' + concept.name + ' (' + concept.fullyQualifiedName + ', ' + concept.path + ')');
    }
    if (concept.base && language.concepts[concept.base]) {
        lines.push('base: ' + spell(language.concepts[concept.base].key));
    }
    if (concept.mixins.length > 0) {
        lines.push('mixins: ' + concept.mixins.map(function (mixin) {
            return mixin.key ? spell(mixin.key) : (mixin.name || mixin.path);
        }).join(', '));
    }
    var attrNames = Object.keys(concept.attributes);
    if (attrNames.length > 0) {
        lines.push('attributes: ' + attrNames.join(', '));
    }
    var pointerNames = Object.keys(concept.pointers);
    if (pointerNames.length > 0) {
        lines.push('pointers: ' + pointerNames.map(function (name) {
            return name + ' → ' + targetText(concept.pointers[name].targets);
        }).join('; '));
    }
    var setNames = Object.keys(concept.sets);
    if (setNames.length > 0) {
        lines.push('sets: ' + setNames.map(function (name) {
            return name + ' → ' + targetText(concept.sets[name].targets);
        }).join('; '));
    }
    if (concept.children && concept.children.targets.length > 0) {
        lines.push('children: ' + targetText(concept.children.targets));
    }
    return lines.join('\n');
}

function positionAt(text, index) {
    var line = 0;
    var character = 0;
    var i;
    for (i = 0; i < index && i < text.length; i += 1) {
        if (text.charAt(i) === '\n') {
            line += 1;
            character = 0;
        } else {
            character += 1;
        }
    }
    return {line: line, character: character};
}

function offsetAt(text, position) {
    var lines = text.split('\n');
    var offset = 0;
    var line = Math.min(position.line, lines.length);
    var i;
    for (i = 0; i < line; i += 1) {
        offset += lines[i].length + 1;
    }
    return offset + (position.character || 0);
}

function rangeOf(text, index, length) {
    return {
        start: positionAt(text, index),
        end: positionAt(text, index + length)
    };
}

// A quantifier domain: a concept, or `descendants(Concept)`. The group captures the concept.
var DOMAIN = '(?:descendants\\s*\\(\\s*)?(ID)';

function bindingsBefore(text, index) {
    var re = idRe('(?:forall|exists|one)\\s+(ID)\\s+in\\s+' + DOMAIN, 'g');
    var bindings = {};
    var match;
    while ((match = re.exec(text))) {
        if (match.index > index) {
            break;
        }
        bindings[unquote(match[1])] = unquote(match[2]);
    }
    return bindings;
}

function filterByPrefix(items, prefix) {
    if (!prefix) {
        return items;
    }
    var lower = unquote(prefix).toLowerCase();
    return items.filter(function (item) {
        return unquote(item.label).toLowerCase().indexOf(lower) === 0;
    });
}

/**
 * Language server for one META snapshot. Call again with a new language
 * after the project META changes; this instance does not watch the project.
 */
function createLanguageServer(language) {
    language = withKeys(language);
    // A key names one concept; a bare name shared by several concepts names all of them.
    function conceptsNamed(word) {
        var name = unquote(word);
        var paths = language.byKey && language.byKey[name] ? [language.byKey[name]] : (language.byName[name] || []);
        return paths.map(function (metaPath) {
            return language.concepts[metaPath];
        });
    }

    function typeItems() {
        return Object.keys(language.concepts).map(function (metaPath) {
            var concept = language.concepts[metaPath];
            var detail = concept.isAbstract ? 'abstract concept' : 'concept';
            if (concept.key !== concept.name) {
                detail += ' ' + concept.name + ' at ' + concept.path;
            }
            return {
                label: spell(concept.key),
                kind: 'type',
                detail: detail,
                documentation: conceptDocumentation(language, concept)
            };
        });
    }

    function itemsFor(text, offset, receiver, namespace, partial) {
        var typeName = bindingsBefore(text, offset)[unquote(receiver)] || receiver;
        var items = [];
        conceptsNamed(typeName).forEach(function (concept) {
            items = items.concat(memberItems(concept, namespace));
        });
        return filterByPrefix(items, partial || '');
    }

    function getCompletions(text, position) {
        var offset = offsetAt(text, position || {line: 0, character: 0});
        var prefix = text.slice(0, offset);
        var pointerMatch = prefix.match(idRe('(ID)->(ID_TYPING)?$'));
        var setMatch = prefix.match(idRe('(ID)\\[(ID_TYPING)?$'));
        var memberMatch = prefix.match(idRe('(ID)\\.(ID_TYPING)?$'));
        var typeMatch;
        var items;

        if (pointerMatch) {
            return itemsFor(text, offset, pointerMatch[1], 'pointer', pointerMatch[2]);
        }
        if (setMatch) {
            return itemsFor(text, offset, setMatch[1], 'set', setMatch[2]);
        }
        if (memberMatch) {
            return itemsFor(text, offset, memberMatch[1], 'attribute', memberMatch[2]);
        }

        typeMatch = prefix.match(idRe('\\b(?:in|for)\\s+(ID_TYPING)$')) ||
            prefix.match(idRe('\\bdescendants\\s*\\(\\s*(ID_TYPING)$'));
        if (typeMatch) {
            return filterByPrefix(typeItems(), typeMatch[1]);
        }

        var wordMatch = prefix.match(idRe('(ID_TYPING)$'));
        items = KEYWORDS.map(function (keyword) {
            return {label: keyword.label, kind: 'keyword', detail: keyword.detail, documentation: keyword.documentation};
        }).concat(FUNCTIONS.map(function (fn) {
            return {label: fn.label, kind: 'function', detail: fn.detail, documentation: fn.documentation};
        })).concat(typeItems());
        return filterByPrefix(items, wordMatch ? wordMatch[1] : '');
    }

    function getHover(text, position) {
        var offset = offsetAt(text, position || {line: 0, character: 0});
        var head = text.slice(0, offset);
        var tail = text.slice(offset);
        var before = head.match(/(?:«[^»\n]*|[A-Za-z_]\w*)$/);
        var quoted = before && before[0].charAt(0) === '«';
        var after = tail.match(quoted ? /^[^»\n]*»?/ : /^[A-Za-z_]\w*/);
        var word = (before ? before[0] : '') + (after ? after[0] : '');
        var wordStart = offset - (before ? before[0].length : 0);
        var concepts;

        if (!word) {
            return null;
        }

        concepts = conceptsNamed(word);
        if (concepts.length > 0) {
            return {
                contents: concepts.map(function (concept) {
                    return conceptDocumentation(language, concept);
                }).join('\n\n'),
                range: rangeOf(text, wordStart, word.length)
            };
        }

        var access = head.slice(0, wordStart).match(idRe('(ID)(->|\\.|\\[)$'));
        if (access) {
            var namespace = access[2] === '->' ? 'pointer' : (access[2] === '[' ? 'set' : 'attribute');
            var typeName = bindingsBefore(text, wordStart)[unquote(access[1])] || access[1];
            var docs = [];
            conceptsNamed(typeName).forEach(function (concept) {
                var detail = memberDetail(concept, namespace, unquote(word));
                if (detail) {
                    docs.push(detail);
                }
            });
            if (docs.length > 0) {
                return {
                    contents: docs.join('\n'),
                    range: rangeOf(text, wordStart, word.length)
                };
            }
        }

        return null;
    }

    function unknownType(text, diagnostics, index, name) {
        if (conceptsNamed(name).length > 0) {
            if (conceptsNamed(name).length > 1) {
                diagnostics.push({
                    range: rangeOf(text, index, name.length),
                    message: 'Concept name \'' + name + '\' is defined by more than one META node. Write one of: ' +
                        conceptsNamed(name).map(function (concept) {
                            return spell(concept.key);
                        }).sort().join(', ') + '.',
                    severity: 'warning'
                });
            }
            return;
        }
        diagnostics.push({
            range: rangeOf(text, index, name.length),
            message: 'Unknown concept \'' + name + '\'. META concepts: ' + Object.keys(language.concepts).map(function (metaPath) {
                return spell(language.concepts[metaPath].key);
            }).sort().join(', '),
            severity: 'error'
        });
    }

    function checkAccess(text, diagnostics, match, namespace) {
        var receiver = unquote(match[1]);
        var memberName = unquote(match[2]);
        var typeName = bindingsBefore(text, match.index)[receiver];
        var concepts;
        var present = false;
        var elsewhere = [];
        if (!typeName) {
            return;
        }
        concepts = conceptsNamed(typeName);
        if (concepts.length === 0) {
            return;
        }
        concepts.forEach(function (concept) {
            if (hasMember(concept, namespace, memberName)) {
                present = true;
                return;
            }
            otherNamespaces(concept, memberName, namespace).forEach(function (kind) {
                if (elsewhere.indexOf(kind) === -1) {
                    elsewhere.push(kind);
                }
            });
        });
        if (present) {
            return;
        }
        diagnostics.push({
            range: rangeOf(text, match.index + match[0].lastIndexOf(match[2]), match[2].length),
            message: accessMessage(typeName, memberName, namespace, elsewhere),
            severity: 'error'
        });
    }

    function accessMessage(typeName, memberName, namespace, elsewhere) {
        if (elsewhere.length === 0) {
            return '\'' + memberName + '\' is not ' + namespacePhrase(namespace) + ' of ' + typeName + '.';
        }
        return '\'' + memberName + '\' is ' + elsewhere.map(namespacePhrase).join(' and ') +
            ' of ' + typeName + '. Use \'' + elsewhere.map(syntaxHint).join('\' or \'') + '\'.';
    }

    function validate(text) {
        var diagnostics = [];
        var setRe = idRe('constraintset\\s+\\w+\\s+for\\s+(ID)', 'g');
        var quantRe = idRe('(?:forall|exists|one)\\s+ID\\s+in\\s+' + DOMAIN, 'g');
        var descendantsRe = idRe('\\bdescendants\\s*\\(\\s*(ID)', 'g');
        var supportedRe = idRe('\\bsupported\\s*\\([^,()]*,\\s*(ID)\\s*,\\s*(ID)\\s*(?:,\\s*(ID)\\s*->)?', 'g');
        var at;
        var attributeRe = idRe('(?:\\b|(?=«))(ID)\\.(ID)', 'g');
        var pointerRe = idRe('(?:\\b|(?=«))(ID)->(ID)', 'g');
        var setAccessRe = idRe('(?:\\b|(?=«))(ID)\\[(ID)\\]', 'g');
        var match;

        while ((match = setRe.exec(text))) {
            unknownType(text, diagnostics, match.index + match[0].lastIndexOf(match[1]), match[1]);
        }
        while ((match = quantRe.exec(text))) {
            unknownType(text, diagnostics, match.index + match[0].lastIndexOf(match[1]), match[1]);
        }
        while ((match = descendantsRe.exec(text))) {
            // A quantifier domain was checked above; this covers count(descendants(T)) and the like.
            if (!/\bin\s*$/.test(text.slice(0, match.index))) {
                unknownType(text, diagnostics, match.index + match[0].lastIndexOf(match[1]), match[1]);
            }
        }
        while ((match = supportedRe.exec(text))) {
            at = match.index + match[0].length;
            match.slice(1).filter(Boolean).reverse().forEach(function (concept) {
                at = text.lastIndexOf(concept, at - 1);
                unknownType(text, diagnostics, at, concept);
            });
        }
        while ((match = attributeRe.exec(text))) {
            checkAccess(text, diagnostics, match, 'attribute');
        }
        while ((match = pointerRe.exec(text))) {
            checkAccess(text, diagnostics, match, 'pointer');
        }
        while ((match = setAccessRe.exec(text))) {
            checkAccess(text, diagnostics, match, 'set');
        }
        return diagnostics;
    }

    return {
        language: language,
        getCompletions: getCompletions,
        getHover: getHover,
        validate: validate
    };
}

/**
 * The META as WebGME's META check (`checkNode`, metarules.js) reads it, for lean/WebGMELean/Metamodel.lean: per concept,
 * by path, what `getJsonMeta` reports (children, pointers and sets with their targets and bounds, attribute
 * descriptors, aspects), its base and its mixins. Bases outside the META are concepts too, with no rules, as a node's
 * concepts go through them.
 *
 * @param {object} core - WebGME core of the loaded commit
 * @param {object} node - any node in that commit
 * @return {object} path to concept
 */
function readMetaRules(core, node) {
    var metaNodes = core.getAllMetaNodes(node);
    var concepts = {};
    function items(rule) {
        rule = rule || {items: [], minItems: [], maxItems: []};
        return (rule.items || []).map(function (target, i) {
            return {target: target, min: Number(rule.minItems[i]), max: Number(rule.maxItems[i])};
        });
    }
    function add(conceptNode) {
        var conceptPath = core.getPath(conceptNode);
        var base;
        var json;
        if (concepts[conceptPath]) {
            return;
        }
        base = core.getBase(conceptNode);
        concepts[conceptPath] = {name: core.getAttribute(conceptNode, 'name'), base: base ? core.getPath(base) : null,
            mixins: [], children: [], rels: {}, attrs: {}, aspects: [], inMeta: !!metaNodes[conceptPath]};
        if (metaNodes[conceptPath]) {
            json = core.getJsonMeta(conceptNode);
            Object.assign(concepts[conceptPath], {
                mixins: core.getMixinPaths(conceptNode),
                children: items(json.children),
                rels: Object.keys(json.pointers || {}).sort().reduce(function (rels, name) {
                    var rule = json.pointers[name];
                    rels[name] = {items: items(rule), max: typeof rule.max === 'number' ? rule.max : null};
                    return rels;
                }, {}),
                attrs: Object.keys(json.attributes || {}).sort().reduce(function (attrs, name) {
                    var meta = json.attributes[name] || {};
                    attrs[name] = {type: String(meta.type || ''), enum: Array.isArray(meta.enum) ? meta.enum.slice() : null,
                        min: typeof meta.min === 'number' ? meta.min : null, max: typeof meta.max === 'number' ? meta.max : null,
                        regexp: typeof meta.regexp === 'string' && meta.regexp !== '' ? meta.regexp : null,
                        readonly: meta.readonly === true};
                    return attrs;
                }, {}),
                aspects: Object.keys(json.aspects || {}).sort()
            });
        }
        if (base) {
            add(base);
        }
    }
    Object.keys(metaNodes).forEach(function (metaPath) {
        add(metaNodes[metaPath]);
    });
    return concepts;
}

/**
 * What `checkNode` reads of a node beyond its relations and attribute values: its concept (META type), whether it is
 * the root or a library root (not checked), in the META, the attributes with a value of its own, and its crosscuts.
 */
function nodeMetaFacts(core, node) {
    var metaType = core.getMetaType(node);
    return {
        concept: metaType ? core.getPath(metaType) : null,
        skip: core.getPath(node) === '' || core.isLibraryRoot(node) === true,
        isMeta: core.isMetaNode(node) === true,
        own: (core.getOwnAttributeNames(node) || []).slice().sort(),
        crossCuts: (core.getRegistry(node, 'CrossCuts') || []).map(function (crossCut) {
            return crossCut && crossCut.SetID;
        }).filter(function (name) { return typeof name === 'string'; }).sort()
    };
}

var api = {
    buildLanguage: buildLanguage,
    assignKeys: assignKeys,
    withKeys: withKeys,
    readMetaRules: readMetaRules,
    nodeMetaFacts: nodeMetaFacts,
    createLanguageServer: createLanguageServer
};

if (typeof module === 'object' && module && module.exports) {
    leanFix = require('./leanFix');
    module.exports = api;
} else if (typeof define === 'function' && define.amd) {
    define(['webgme-lean/leanFix'], function (loaded) {
        leanFix = loaded;
        return api;
    });
}
