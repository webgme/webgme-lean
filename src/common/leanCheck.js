/**
 * Builds one self-contained Lean file for a model instance and the
 * constraints that apply to it. The file is what the Lean compiler checks.
 */

(function (root, factory) {
    if (typeof module === 'object' && module && module.exports) {
        module.exports = factory(require('./constraintCheck'), require('./leanFix'));
    } else if (typeof define === 'function' && define.amd) {
        define(['webgme-lean/constraintCheck', 'webgme-lean/leanFix'], factory);
    }
}(this, function (constraintCheck, leanFix) {
    'use strict';

    // Names follow docs/naming.md: the same functions generate the types this file refers to.
    function leanIdent(name) {
        return leanFix.leanAtom(String(name));
    }

    function ctorIdent(conceptKey) {
        return leanFix.ctorIdent(conceptKey);
    }

    // A name read back from Lean text: the characters inside «», or the identifier itself.
    var LEAN_NAME = '(?:[A-Za-z0-9_\']+|«[^»\\n]*»)';

    function unquote(name) {
        var text = String(name || '');
        return text.charAt(0) === '«' && text.charAt(text.length - 1) === '»' ? text.slice(1, -1) : text;
    }

    function leanString(value) {
        return '"' + String(value)
            .replace(/\\/g, '\\\\')
            .replace(/"/g, '\\"')
            .replace(/\n/g, '\\n')
            .replace(/\r/g, '\\r') + '"';
    }

    function defName(id) {
        if (id === '' || id === null || id === undefined) {
            return 'n_root';
        }
        return leanIdent('n' + String(id).replace(/\//g, '_'));
    }

    function fail(message) {
        return {ok: false, error: message, source: ''};
    }

    function typeChain(types, name) {
        var names = [];
        var current = types[name];
        var guard = 0;
        while (current && guard < 32) {
            names.push(current.name);
            current = current.baseType ? types[current.baseType] : null;
            guard += 1;
        }
        return names;
    }

    // Whether a node of this type may be the target of a pointer with these target types (by base or mixin).
    function allowedTarget(types, metaType, targetTypes) {
        var queue = [metaType];
        var seen = {};
        var current;
        if (!targetTypes || targetTypes.length === 0) {
            return true;
        }
        while (queue.length) {
            current = queue.shift();
            if (!current || seen[current] || !types[current]) {
                continue;
            }
            seen[current] = true;
            if (targetTypes.indexOf(current) !== -1) {
                return true;
            }
            queue.push(types[current].baseType);
            (types[current].mixins || []).forEach(function (mixin) { queue.push(mixin); });
        }
        return false;
    }

    function isSubtype(types, child, parent) {
        return typeChain(types, child).indexOf(parent) !== -1;
    }

    // Members from the root of the base chain down. A member a subtype redefines keeps the
    // ancestor's definition, as the generated structure does (one field per name).
    function inherited(types, name, key) {
        var items = [];
        var seen = {};
        typeChain(types, name).slice().reverse().forEach(function (typeName) {
            var type = types[typeName];
            (type && type[key] || []).forEach(function (item) {
                if (seen[item.name]) {
                    return;
                }
                seen[item.name] = true;
                items.push(item);
            });
        });
        return items;
    }

    // The concept that declares a member, as the generated structure has it (first one up the chain).
    function declaringType(types, name, key, member) {
        var owner = null;
        typeChain(types, name).slice().reverse().forEach(function (typeName) {
            var type = types[typeName];
            if (owner) {
                return;
            }
            (type && type[key] || []).forEach(function (item) {
                if (item.name === member) {
                    owner = typeName;
                }
            });
        });
        return owner || name;
    }

    // Same rule as the domain generator's targetTypeOf: a pointer or set whose targets can lead
    // back to its owner (or that has no targets) holds node ids, not node values.
    function holdsIds(types, owner, targets) {
        var seen = {};
        var stack;
        if (!targets || !targets.length) {
            return true;
        }
        stack = targets.slice();
        while (stack.length) {
            var next = stack.pop();
            var type = types[next];
            if (next === owner) {
                return true;
            }
            if (seen[next] || !type) {
                continue;
            }
            seen[next] = true;
            (type.pointers || []).forEach(function (pointer) {
                stack.push.apply(stack, pointer.targetTypes || []);
            });
            (type.sets || []).forEach(function (set) {
                stack.push.apply(stack, set.memberTypes || []);
            });
        }
        return false;
    }

    function fcoView(expr, env, types, scopeType) {
        var value = translateExpr(expr, env, types, scopeType);
        var typeName = null;
        var bound;
        if (expr && expr.k === 'name') {
            bound = boundVar(env, expr.name);
            if (bound && bound.typeName) {
                typeName = bound.typeName;
            }
        }
        if (typeName === 'FCO') {
            return value;
        }
        return '(' + value + '.toFCO)';
    }

    function effectiveContainments(types, typeName) {
        var seen = {};
        var rules = [];
        var queue = typeName ? [typeName] : [];
        var guard = {};
        while (queue.length) {
            var currentName = queue.shift();
            var current;
            if (!currentName || guard[currentName]) {
                continue;
            }
            guard[currentName] = true;
            current = types[currentName];
            if (!current) {
                continue;
            }
            (current.containments || []).forEach(function (rule) {
                if (!rule.childType || seen[rule.childType]) {
                    return;
                }
                seen[rule.childType] = true;
                rules.push(rule);
            });
            if (current.baseType) {
                queue.push(current.baseType);
            }
            (current.mixins || []).forEach(function (mixinName) {
                queue.push(mixinName);
            });
        }
        return rules;
    }

    function containedNames(types, scopeType) {
        var names = {};
        effectiveContainments(types, scopeType).forEach(function (child) {
            if (child.childType) {
                names[child.childType] = true;
            }
        });
        return names;
    }

    function collectionHosts(types, scopeType, typeName) {
        var contained = containedNames(types, scopeType);
        var hosts = [];
        var host = null;
        var chain;
        var index;
        if (contained[typeName]) {
            hosts.push(typeName);
        }
        Object.keys(contained).forEach(function (childName) {
            if (childName !== typeName && isSubtype(types, childName, typeName)) {
                hosts.push(childName);
            }
        });
        if (!contained[typeName]) {
            chain = typeChain(types, typeName);
            for (index = 1; index < chain.length; index += 1) {
                if (contained[chain[index]]) {
                    host = chain[index];
                    break;
                }
            }
            if (host) {
                hosts.push(host);
            }
        }
        if (!hosts.length) {
            throw new Error(typeName + ' is not contained in ' + scopeType + ' directly. For every ' + typeName +
                ' at any depth, write descendants(' + typeName + ').');
        }
        return hosts;
    }

    function collection(types, scopeType, typeName, modelName) {
        var contained = containedNames(types, scopeType);
        var parts = [];
        var host = null;
        var chain;
        var index;
        if (contained[typeName]) {
            parts.push('(_Contained.children (child := ' + leanIdent(typeName) + ') ' + modelName + ')');
        }
        Object.keys(contained).forEach(function (childName) {
            if (childName !== typeName && isSubtype(types, childName, typeName)) {
                parts.push('(((_Contained.children (child := ' + leanIdent(childName) + ') ' +
                    modelName + ').map fun (n : ' + leanIdent(childName) + ') => (n : ' + leanIdent(typeName) + ')))');
            }
        });
        if (!contained[typeName]) {
            chain = typeChain(types, typeName);
            for (index = 1; index < chain.length; index += 1) {
                if (contained[chain[index]]) {
                    host = chain[index];
                    break;
                }
            }
            if (host) {
                parts.push('(((_Contained.children (child := ' + leanIdent(host) + ') ' + modelName +
                    ').filter fun (n : ' + leanIdent(host) + ') => n._type == .' + ctorIdent(typeName) + '))');
            }
        }
        if (!parts.length) {
            throw new Error(typeName + ' is not contained in ' + scopeType + ' directly. For every ' + typeName +
                ' at any depth, write descendants(' + typeName + ').');
        }
        if (parts.length === 1) {
            return parts[0];
        }
        return '(' + parts.join(' ++ ') + ')';
    }

    // Every node of `typeName` below the scope, at any depth. The model module supplies the
    // `_Descendants` instance; see emitDescendants.
    function descendantsCollection(typeName, modelName, below, env, scopeType) {
        var bound = below && boundVar(env, below);
        if (below && !bound) {
            throw new Error('Unknown name "' + below + '" in descendants(' + typeName + ', ' + below + ').');
        }
        if (bound) {
            return '(_Below.below ' + leanIdent(scopeType) + ' (node := ' + leanIdent(typeName) + ') ' +
                bound.lean + '._id)';
        }
        return '(_Descendants.descendants (node := ' + leanIdent(typeName) + ') ' + modelName + ')';
    }

    // The collection a quantifier ranges over, and the Lean type of its elements.
    function quantDomain(expr, types, scopeType, modelName, env) {
        var elementType = expr.domain;
        var contained;
        var chain;
        var index;
        if (expr.within === 'collection') {
            return collectionOf(expr.collection, env, types, scopeType, modelName);
        }
        if (!types[expr.domain]) {
            throw new Error('Unknown concept "' + expr.domain + '".');
        }
        if (expr.within === 'descendants') {
            return {list: descendantsCollection(expr.domain, modelName, expr.below, env, scopeType),
                elementType: expr.domain};
        }
        contained = containedNames(types, scopeType);
        if (!contained[expr.domain]) {
            chain = typeChain(types, expr.domain);
            for (index = 1; index < chain.length; index += 1) {
                if (contained[chain[index]]) {
                    elementType = chain[index];
                    break;
                }
            }
        }
        return {list: collection(types, scopeType, expr.domain, modelName), elementType: elementType};
    }

    // The concept named by `descendants(T)`.
    function descendantsArg(expr) {
        var arg = expr.args && expr.args[0];
        if (expr.args.length < 1 || expr.args.length > 2 || !arg || arg.k !== 'name' ||
                (expr.args[1] && expr.args[1].k !== 'name')) {
            throw new Error('descendants takes a concept and optionally a node to look below, as in ' +
                'descendants(Hazard) or descendants(Hazard, m).');
        }
        return arg.name;
    }

    // The node a `descendants(T, m)` call looks below, or null for the scope.
    function descendantsBelow(expr) {
        return expr.args[1] ? expr.args[1].name : null;
    }

    var fresh = 0;

    // A name for a variable of the generated code that no rule can use: rule variables do not start with `_`.
    function freshVar(stem) {
        fresh += 1;
        return '_' + stem + fresh;
    }

    // Every node in the scope, below it, as FCO. Only with `.siblings`, `.children` in all/any, and reachableBy.
    function allNodes(modelName) {
        return descendantsCollection('FCO', modelName);
    }

    // The children of x as nodes, not as ids, so that all/any can read them.
    function childNodes(expr, env, types, scopeType) {
        var node = freshVar('n');
        return '(' + allNodes(env.model) + '.filter fun (' + node + ' : FCO) => ' + node + '._parent == some ' +
            fcoView(expr, env, types, scopeType) + '._id)';
    }

    // The other nodes in the parent of x. Empty for the scope itself, whose parent the check does not read.
    function siblingNodes(expr, env, types, scopeType) {
        var node = freshVar('n');
        var x = fcoView(expr, env, types, scopeType);
        return '(' + allNodes(env.model) + '.filter fun (' + node + ' : FCO) => ' + node + '._parent == ' + x + '._parent && ' +
            node + '._id != ' + x + '._id)';
    }

    // The parts of `pointingTo(x, T, "p")`: the elements of type T whose pointer p points at x.
    function pointingArgs(expr) {
        var args = expr.args || [];
        var pointer = args[2] && (args[2].k === 'str' ? args[2].v : args[2].k === 'name' ? args[2].name : null);
        if (args.length !== 3 || args[1].k !== 'name' || !pointer) {
            throw new Error('pointingTo takes an element, a concept and a pointer, as in pointingTo(s, Transition, "dst").');
        }
        return {item: args[0], concept: args[1].name, pointer: pointer};
    }

    function pointingTo(expr, env, types, scopeType) {
        var parts = pointingArgs(expr);
        var t = freshVar('p');
        var next = {model: env.model, vars: Object.create(env.vars)};
        if (!types[parts.concept]) {
            throw new Error('Unknown concept "' + parts.concept + '".');
        }
        if (!inherited(types, parts.concept, 'pointers').some(function (item) { return item.name === parts.pointer; })) {
            throw new Error(parts.concept + ' has no pointer "' + parts.pointer + '", which pointingTo(...) reads.');
        }
        next.vars[t] = {lean: t, typeName: parts.concept};
        return '(' + descendantsCollection(parts.concept, env.model) + '.filter fun (' + t + ' : ' + leanIdent(parts.concept) +
            ') => decide ' + wrapped(translateProp({k: 'bin', op: '==', left: {k: 'ptr', expr: {k: 'name', name: t}, name: parts.pointer},
            right: parts.item}, next, types, scopeType)) + ')';
    }

    /**
     * What `all(x in C, ...)` and `any(x in C, ...)` range over: the Lean list, and the concept of its elements. Children and
     * siblings are nodes of any concept, so only what every node has can be read from them.
     */
    function collectionOf(expr, env, types, scopeType, modelName) {
        var at = Object.assign({}, env, {model: modelName || env.model});
        var bound;
        var members;
        if (expr && expr.k === 'name' && types[expr.name]) {
            return quantDomain({domain: expr.name, within: 'children'}, types, scopeType, at.model, at);
        }
        if (expr && expr.k === 'call' && expr.name === 'descendants') {
            return {list: translateExpr(expr, at, types, scopeType), elementType: descendantsArg(expr)};
        }
        if (expr && expr.k === 'call' && expr.name === 'pointingTo') {
            return {list: pointingTo(expr, at, types, scopeType), elementType: pointingArgs(expr).concept};
        }
        if (expr && expr.k === 'attr' && expr.name === 'children') {
            return {list: childNodes(expr.expr, at, types, scopeType), elementType: 'FCO'};
        }
        if (expr && expr.k === 'attr' && expr.name === 'siblings') {
            return {list: siblingNodes(expr.expr, at, types, scopeType), elementType: 'FCO'};
        }
        if (expr && expr.k === 'set' && expr.index && expr.index.k === 'str' && expr.expr.k === 'name') {
            bound = boundVar(at, expr.expr.name);
            inherited(types, bound ? bound.typeName : '', 'sets').forEach(function (item) {
                if (item.name === expr.index.v) {
                    members = item.memberTypes || [];
                }
            });
            if (members && members.length === 1 &&
                    !holdsIds(types, declaringType(types, bound.typeName, 'sets', expr.index.v), members)) {
                return {list: translateExpr(expr, at, types, scopeType), elementType: members[0]};
            }
            throw new Error('all and any can range over a set only when it holds elements of one concept.');
        }
        if (expr && expr.k === 'call' && expr.name === 'csvToStrings') {
            return {list: translateExpr(expr, at, types, scopeType), elementType: 'String'};
        }
        if (expr && expr.k === 'call' && helpers[expr.name] && /^List /.test(helpers[expr.name].returns)) {
            // A list that a theory's Lean function gives: of values, or of elements of a concept.
            return {list: helperCall(expr, at, types, scopeType), elementType: helpers[expr.name].returns.slice(5)};
        }
        throw new Error('all and any range over a concept, descendants(...), pointingTo(...), a set, x.children, x.siblings, ' +
            'csvToStrings(...) or a list that a theory function gives.');
    }

    /** `connectedStd(a, b, Connection, directed)`: a connection runs from a to b; `undirected`: in either direction. */
    function direction(expr, form) {
        var word = expr.args[3];
        if (expr.args.length !== 4 || expr.args[2].k !== 'name' || !word || word.k !== 'name' ||
                (word.name !== 'directed' && word.name !== 'undirected')) {
            throw new Error(form + ' takes two elements, a connection concept and directed or undirected, as in ' +
                form + '(a, b, Flow, directed).');
        }
        return word.name;
    }

    // connectedStd(...) as the `exists` it stands for, so that it is proved and explained like one.
    function desugar(constraints) {
        function walk(expr) {
            var out;
            var c;
            var way;
            var arrow;
            if (Array.isArray(expr)) {
                return expr.map(walk);
            }
            if (!expr || typeof expr !== 'object') {
                return expr;
            }
            if (expr.k === 'call' && expr.name === 'connectedStd') {
                way = direction(expr, 'connectedStd');
                c = {k: 'name', name: freshVar('c')};
                arrow = function (from, to) {
                    return {k: 'bin', op: 'and',
                        left: {k: 'bin', op: '==', left: {k: 'ptr', expr: c, name: 'src'}, right: walk(from)},
                        right: {k: 'bin', op: '==', left: {k: 'ptr', expr: c, name: 'dst'}, right: walk(to)}};
                };
                return {k: 'quant', q: 'exists', variable: c.name, domain: expr.args[2].name, within: 'descendants', below: null,
                    condition: null, body: way === 'directed' ? arrow(expr.args[0], expr.args[1]) :
                        {k: 'bin', op: 'or', left: arrow(expr.args[0], expr.args[1]), right: arrow(expr.args[1], expr.args[0])}};
            }
            out = {};
            Object.keys(expr).forEach(function (key) {
                out[key] = walk(expr[key]);
            });
            return out;
        }
        return constraints.map(function (constraint) {
            return Object.assign({}, constraint, {body: walk(constraint.body)});
        });
    }

    /**
     * The parts of `reachableStd(a, b, Connection, directed | undirected)` and `reachableBy(a, b, "pointer")`: a chain of one or more
     * connections, or of pointers, leads from a to b.
     */
    function reachArgs(expr, types) {
        var args = expr.args || [];
        var pointer;
        if (expr.name === 'reachableStd') {
            var way = direction(expr, 'reachableStd');
            if (!types[args[2].name]) {
                throw new Error('Unknown concept "' + args[2].name + '".');
            }
            ['src', 'dst'].forEach(function (end) {
                if (!inherited(types, args[2].name, 'pointers').some(function (item) { return item.name === end; })) {
                    throw new Error(args[2].name + ' has no pointer "' + end + '", which reachableStd(...) follows.');
                }
            });
            return {a: args[0], b: args[1], connection: args[2].name, both: way === 'undirected',
                key: 'std ' + args[2].name + ' ' + way, concepts: [args[2].name]};
        }
        pointer = args[2] && (args[2].k === 'str' ? args[2].v : args[2].k === 'name' ? args[2].name : null);
        if (args.length !== 3 || !pointer) {
            throw new Error('reachableBy takes two elements and a pointer, as in reachableBy(a, b, "next").');
        }
        if (!Object.keys(types).some(function (name) {
            return (types[name].pointers || []).some(function (item) { return item.name === pointer; });
        })) {
            throw new Error('No concept has a pointer "' + pointer + '", which reachableBy(...) follows.');
        }
        return {a: args[0], b: args[1], pointer: pointer, key: 'pointer ' + pointer, concepts: ['FCO']};
    }

    function reachCalls(constraints, types) {
        var found = [];
        eachExpr(constraints, function (expr) {
            if (expr.k === 'call' && (expr.name === 'reachableStd' || expr.name === 'reachableBy')) {
                var parts = reachArgs(expr, types);
                if (!found.some(function (other) { return other.key === parts.key; })) {
                    found.push(parts);
                }
            }
        });
        return found;
    }

    function reachName(parts) {
        return leanFix.derivedIdent('_reach', parts.pointer ? 'by_' + parts.pointer :
            parts.connection + (parts.both ? '_undirected' : '_directed'));
    }

    // The graph that reachableStd or reachableBy walks: one arrow per connection, or per pointer that is set.
    function reachDef(parts, scopeType) {
        var scope = leanIdent(scopeType);
        var arrows = parts.pointer ?
            '(' + scope + '.toFCO checked :: ' + allNodes('checked') + ').filterMap fun n =>\n' +
                '      _edge ' + scope + ' (some n._id) (n._pointers.lookup ' + leanString(parts.pointer) + ')' :
            descendantsCollection(parts.connection, 'checked') + '.filterMap fun c =>\n' +
                '      _edge ' + scope + ' (c._pointers.lookup "src") (c._pointers.lookup "dst")';
        return [
            '-- ' + (parts.pointer ? 'One arrow for each pointer ' + parts.pointer + ' that is set.' :
                'One arrow for each ' + parts.connection + (parts.both ? ', in both directions.' : ', from src to dst.')),
            'def ' + reachName(parts) + ' (checked : ' + scope + ') [_Numbered ' + scope + '] [_Descendants ' + scope + ' ' +
                leanIdent(parts.concepts[0]) + '] : WebGMELean.Graph :=',
            '  let g : WebGMELean.Graph := ⟨' + arrows + '⟩',
            '  ' + (parts.both ? 'g.both' : 'g'),
            ''
        ];
    }

    function reachProp(expr, env, types, scopeType) {
        var parts = reachArgs(expr, types);
        function number(item) {
            return '(_numberOf ' + leanIdent(scopeType) + ' ' + fcoView(item, env, types, scopeType) + '._id)';
        }
        return '((' + reachName(parts) + ' ' + env.model + ').Path ' + number(parts.a) + ' ' + number(parts.b) + ')';
    }

    // Functions that a theory of the set gives to rules (docs/always.md). Set by buildProgram.
    var helpers = {};
    var VALUE_TYPES = {Nat: true, Int: true, String: true, Bool: true, Float: true};

    // Functions on text, built into the language and written in Lean in lean/WebGMELean/Text.lean, with what they give.
    var TEXT_FUNCTIONS = {csvToStrings: 'List String', isInt: 'Bool', stringToInt: 'Int'};

    function textCall(expr, env, types, scopeType) {
        if (expr.args.length !== 1 || valueType(expr.args[0], env, types) !== 'String') {
            throw new Error(expr.name + ' takes one text, as in ' + expr.name + '(x.' +
                (expr.name === 'csvToStrings' ? 'ports' : 'multiplicity') + ').');
        }
        return '(WebGMELean.Text.' + expr.name + ' ' + wrapped(translateExpr(expr.args[0], env, types, scopeType)) + ')';
    }

    function usesText(constraints) {
        var found = false;
        eachExpr(constraints, function (expr) {
            found = found || (expr.k === 'call' && !!TEXT_FUNCTIONS[expr.name]);
        });
        return found;
    }

    function helperCall(expr, env, types, scopeType) {
        var helper = helpers[expr.name];
        var given = expr.args.slice();
        var wanted = helper.args.filter(function (kind) { return kind !== 'model'; }).length;
        var args;
        if (given.length !== wanted) {
            throw new Error(expr.name + ' takes ' + wanted + ' argument' + (wanted === 1 ? '' : 's') + ' (' +
                helper.args.filter(function (kind) { return kind !== 'model'; }).join(', ') + '), not ' + given.length + '.');
        }
        args = helper.args.map(function (kind) {
            var arg;
            var bound;
            if (kind === 'model') {
                return env.model;
            }
            arg = given.shift();
            if (VALUE_TYPES[kind] || /^List /.test(kind)) {
                return wrapped(translateExpr(arg, env, types, scopeType));
            }
            bound = arg.k === 'name' ? boundVar(env, arg.name) : null;
            if (bound && bound.typeName && !isSubtype(types, bound.typeName, kind)) {
                throw new Error(expr.name + ' takes a ' + kind + ', and ' + arg.name + ' is a ' + bound.typeName + '.');
            }
            return kind === 'FCO' ? fcoView(arg, env, types, scopeType) : wrapped(translateExpr(arg, env, types, scopeType));
        });
        return '(' + helper.lean + (args.length ? ' ' + args.join(' ') : '') + ')';
    }

    /**
     * The parts of `supported(x, Connection, Evidence)` or
     * `supported(x, Connection, Evidence, Reference->pointer)`: x is supported by way of the
     * Connections that start at it (their `src` and `dst`), down to Evidence. A Reference stands
     * for the node its pointer names.
     */
    function supportArgs(expr) {
        var args = expr.args || [];
        var reference = args[3];
        if (args.length < 3 || args.length > 4 || args[1].k !== 'name' || args[2].k !== 'name' ||
                (reference && (reference.k !== 'ptr' || reference.expr.k !== 'name'))) {
            throw new Error('supported takes a node, a connection concept and an evidence concept, and optionally ' +
                'a reference, as in supported(g, SupportedBy, Solution, SupportRef->Ref).');
        }
        return {
            item: args[0],
            connection: args[1].name,
            evidence: args[2].name,
            reference: reference ? reference.expr.name : null,
            pointer: reference ? reference.name : null,
            concepts: [args[1].name, args[2].name].concat(reference ? [reference.expr.name] : [])
        };
    }

    // The distinct arguments that the constraints' supported(...) calls talk about.
    function supportCalls(constraints) {
        var found = [];
        function walk(expr) {
            if (!expr || typeof expr !== 'object') {
                return;
            }
            if (expr.k === 'call' && expr.name === 'supported') {
                var parts = supportArgs(expr);
                if (!found.some(function (other) { return supportName(other) === supportName(parts); })) {
                    found.push(parts);
                }
            }
            Object.keys(expr).forEach(function (key) {
                if (expr[key] && typeof expr[key] === 'object') {
                    walk(expr[key]);
                }
            });
        }
        (constraints || []).forEach(function (constraint) {
            walk(constraint.body);
        });
        return found;
    }

    function supportName(parts) {
        return leanFix.derivedIdent('_support', parts.concepts.concat(parts.pointer || []).join('_'));
    }

    // The argument as Lean reads it from the model: one arrow per connection and per reference.
    function supportDef(parts, types, scopeType) {
        function all(concept) {
            if (!types[concept]) {
                throw new Error('Unknown concept "' + concept + '".');
            }
            return descendantsCollection(concept, 'checked');
        }
        function hasPointer(concept, pointer) {
            if (!inherited(types, concept, 'pointers').some(function (item) { return item.name === pointer; })) {
                throw new Error(concept + ' has no pointer "' + pointer + '", which supported(...) follows.');
            }
        }
        var connections = all(parts.connection);
        var references = parts.reference && all(parts.reference);
        hasPointer(parts.connection, 'src');
        hasPointer(parts.connection, 'dst');
        if (references) {
            hasPointer(parts.reference, parts.pointer);
        }
        return [
            '-- ' + parts.connection + ' arrows, ending in ' + parts.evidence +
                (references ? '; a ' + parts.reference + ' stands for its ' + parts.pointer : '') + '.',
            'def ' + supportName(parts) + ' (checked : ' + leanIdent(scopeType) + ') [_Numbered ' +
                leanIdent(scopeType) + '] ' + parts.concepts.filter(function (name, index, list) {
                return list.indexOf(name) === index;
            }).map(function (name) {
                return '[_Descendants ' + leanIdent(scopeType) + ' ' + leanIdent(name) + ']';
            }).join(' ') + ' : WebGMELean.Argument where',
            '  arrows :=',
            '    (' + connections + '.filterMap fun c =>',
            '      _arrow ' + leanIdent(scopeType) + ' (c._pointers.lookup "src") (c._pointers.lookup "dst"))' +
                (references ? ' ++' : ''),
            references ? '    (' + references + '.filterMap fun r =>' : null,
            references ? '      _arrow ' + leanIdent(scopeType) + ' (some r._id) (r._pointers.lookup ' +
                leanString(parts.pointer) + '))' : null,
            '  evidence := ' + all(parts.evidence) + '.filterMap fun e => _Numbered.number ' +
                leanIdent(scopeType) + ' e._id',
            ''
        ].filter(function (line) { return line !== null; });
    }

    function supportedProp(expr, env, types, scopeType) {
        var parts = supportArgs(expr);
        return '((' + supportName(parts) + ' ' + env.model + ').Supported (_numberOf ' + leanIdent(scopeType) + ' (' +
            translateExpr(parts.item, env, types, scopeType) + ')._id))';
    }

    // Visits every expression in the constraints.
    function eachExpr(constraints, visit) {
        function walk(expr) {
            if (!expr || typeof expr !== 'object') {
                return;
            }
            if (expr.k) {
                visit(expr);
            }
            Object.keys(expr).forEach(function (key) {
                walk(expr[key]);
            });
        }
        (constraints || []).forEach(function (constraint) {
            walk(constraint.body);
        });
    }

    // Concepts read through `descendants(T, m)`, in the order they first appear.
    function belowTypes(constraints) {
        var found = [];
        eachExpr(constraints, function (expr) {
            var name = expr.k === 'quant' && expr.below ? expr.domain :
                expr.k === 'call' && expr.name === 'descendants' && descendantsBelow(expr) ? descendantsArg(expr) : null;
            if (name && found.indexOf(name) === -1) {
                found.push(name);
            }
        });
        return found;
    }

    function usesOne(constraints) {
        var found = false;
        eachExpr(constraints, function (expr) {
            found = found || (expr.k === 'quant' && expr.q === 'one');
        });
        return found;
    }

    /**
     * The nodes a constraint set can read: every node of a concept it names, what those point at
     * or hold in sets (and so on), and the nodes these sit in. A value read from a node that is
     * kept is the same as in the whole model. Children that are left out are left out of the
     * child lists too, so a constraint may not read those lists itself.
     */
    function readableNodes(nodes, rootId, constraints, types, concepts) {
        var byId = {};
        var parents = {};
        var kept = {};
        var named = {};
        var queue = [rootId];
        eachExpr(constraints, function (expr) {
            [expr.k === 'quant' && expr.domain, expr.k === 'name' && expr.name].forEach(function (name) {
                if (name && types[name]) {
                    named[name] = true;
                }
            });
            if ((expr.k === 'attr' && expr.name === 'children') || (expr.k === 'call' && expr.name === 'children')) {
                throw new Error('A constraint that reads .children needs the whole model; ' +
                    'turn off "Constraints only".');
            }
            if (needsAllNodes(expr)) {
                throw new Error('A constraint that reads ' + (expr.k === 'call' ? expr.name : '.siblings') +
                    ' needs the whole model; turn off "Constraints only".');
            }
        });
        (concepts || []).forEach(function (name) {
            named[name] = true;
        });
        nodes.forEach(function (node) {
            byId[node.id] = node;
            (node.children || []).forEach(function (childId) {
                parents[childId] = node.id;
            });
            if (Object.keys(named).some(function (name) { return isSubtype(types, node.metaType, name); })) {
                queue.push(node.id);
            }
        });
        while (queue.length) {
            var node = byId[queue.pop()];
            if (!node || kept[node.id]) {
                continue;
            }
            kept[node.id] = true;
            queue.push(parents[node.id]);
            Object.keys(node.pointers || {}).forEach(function (name) {
                queue.push(node.pointers[name]);
            });
            Object.keys(node.sets || {}).forEach(function (name) {
                queue.push.apply(queue, node.sets[name] || []);
            });
        }
        return nodes.filter(function (node) {
            return kept[node.id];
        }).map(function (node) {
            return Object.assign({}, node, {children: (node.children || []).filter(function (childId) {
                return kept[childId];
            })});
        });
    }

    // Forms that read every node of the scope: siblings, children in all/any, and chains of pointers.
    function needsAllNodes(expr) {
        return (expr.k === 'attr' && expr.name === 'siblings') ||
            (expr.k === 'quant' && expr.within === 'collection' && expr.collection && expr.collection.k === 'attr' &&
                expr.collection.name === 'children') ||
            (expr.k === 'call' && expr.name === 'reachableBy');
    }

    // Concepts read through `descendants(T)` and the forms built on it, in the order they first appear.
    function descendantTypes(constraints, types) {
        var found = [];
        function note(name) {
            if (found.indexOf(name) === -1) {
                found.push(name);
            }
        }
        function walk(expr) {
            if (!expr || typeof expr !== 'object') {
                return;
            }
            if (expr.k === 'quant' && expr.within === 'descendants' && !expr.below) {
                note(expr.domain);
            }
            if (expr.k === 'call' && expr.name === 'descendants' && !descendantsBelow(expr)) {
                note(descendantsArg(expr));
            }
            if (expr.k === 'call' && expr.name === 'supported') {
                supportArgs(expr).concepts.forEach(note);
            }
            if (expr.k === 'call' && expr.name === 'pointingTo') {
                note(pointingArgs(expr).concept);
            }
            if (expr.k === 'runs') {
                [expr.runs.step, expr.runs.start, expr.runs.state.of].forEach(note);
            }
            if (expr.k === 'call' && (expr.name === 'reachableStd' || expr.name === 'reachableBy')) {
                reachArgs(expr, types || {}).concepts.forEach(note);
            }
            if (expr.k === 'call' && helpers[expr.name]) {
                (helpers[expr.name].descendants || []).forEach(note);
            }
            if (needsAllNodes(expr)) {
                note('FCO');
            }
            Object.keys(expr).forEach(function (key) {
                var value = expr[key];
                if (Array.isArray(value)) {
                    value.forEach(walk);
                } else if (value && typeof value === 'object') {
                    walk(value);
                }
            });
        }
        (constraints || []).forEach(function (constraint) {
            walk(constraint.body);
        });
        return found;
    }

    /**
     * Instance binders so constraint defs elaborate in Domain.lean without the
     * model-specific `_Contained` instances that only exist in Check.lean.
     */
    function containedInstanceBinders(types, scopeType, constraints) {
        var needed = {};
        function noteType(typeName) {
            collectionHosts(types, scopeType, typeName).forEach(function (host) {
                needed[host] = true;
            });
        }
        function walk(expr) {
            if (!expr || typeof expr !== 'object') {
                return;
            }
            if (expr.k === 'call' && expr.name === 'descendants') {
                return;
            }
            if (expr.k === 'call' && expr.name === 'supported') {
                walk(supportArgs(expr).item);
                return;
            }
            if (expr.k === 'name' && types[expr.name]) {
                noteType(expr.name);
            }
            if (expr.k === 'quant' && expr.domain && expr.within !== 'descendants') {
                noteType(expr.domain);
            }
            Object.keys(expr).forEach(function (key) {
                var value = expr[key];
                if (Array.isArray(value)) {
                    value.forEach(walk);
                } else if (value && typeof value === 'object') {
                    walk(value);
                }
            });
        }
        (constraints || []).forEach(function (constraint) {
            walk(constraint.body);
        });
        return Object.keys(needed).sort().map(function (host) {
            return '[_Contained ' + leanIdent(scopeType) + ' ' + leanIdent(host) + ']';
        }).concat(descendantTypes(constraints, types).map(function (typeName) {
            return '[_Descendants ' + leanIdent(scopeType) + ' ' + leanIdent(typeName) + ']';
        })).concat(belowTypes(constraints).map(function (typeName) {
            return '[_Below ' + leanIdent(scopeType) + ' ' + leanIdent(typeName) + ']';
        }), supportCalls(constraints).length || reachCalls(constraints, types).length || runsUsed(constraints) ?
            ['[_Numbered ' + leanIdent(scopeType) + ']'] : []).join(' ');
    }

    // Says which names a concept has when a constraint asks for one it has not.
    function assertMember(expr, kind, name, env, types) {
        var bound = expr.k === 'name' ? boundVar(env, expr.name) : null;
        var what = {attributes: 'attribute', pointers: 'pointer', sets: 'set'}[kind];
        var names;
        if (!bound || !types[bound.typeName] || (kind === 'attributes' && name === 'name')) {
            return;
        }
        names = inherited(types, bound.typeName, kind).map(function (item) { return item.name; });
        if (names.indexOf(name) === -1) {
            throw new Error(bound.typeName + ' has no ' + what + ' "' + name + '". ' + (names.length
                ? 'It has: ' + names.join(', ') + '.' : 'It has no ' + what + 's.'));
        }
    }

    /**
     * Something is read through a pointer, as in x->p.name. That needs the target as a value of one concept. A pointer to several
     * concepts, or one that can lead back to its own concept, holds no such value.
     */
    function assertPlainPointer(expr, env, types) {
        var pointer = expr.expr;
        var bound = pointer && pointer.k === 'ptr' && pointer.expr.k === 'name' ? boundVar(env, pointer.expr.name) : null;
        var targets = [];
        var owner;
        if (!bound) {
            return;
        }
        inherited(types, bound.typeName, 'pointers').forEach(function (item) {
            if (item.name === pointer.name) {
                targets = item.targetTypes || [];
            }
        });
        owner = declaringType(types, bound.typeName, 'pointers', pointer.name);
        if (targets.length > 1 || (targets.length && holdsIds(types, owner, targets))) {
            throw new Error('Nothing can be read through the pointer ' + pointer.name + ' of ' + bound.typeName + ' yet, because it ' +
                (targets.length > 1 ? 'can point to several concepts' : 'can lead back to ' + owner) +
                '. Compare the target with an element instead, as in: exists t in descendants(' + targets[0] + '): ' +
                pointer.expr.name + '->' + pointer.name + ' == t and ...');
        }
    }

    function translateExpr(expr, env, types, scopeType) {
        var left;
        var right;
        var args;
        var owner;
        var pointer;
        var bound;
        if (!expr) {
            throw new Error('The constraint is missing an expression.');
        }
        if (expr.k === 'bool') {
            return expr.v ? 'true' : 'false';
        }
        if (expr.k === 'num') {
            return String(expr.v);
        }
        if (expr.k === 'str') {
            return leanString(expr.v);
        }
        if (expr.k === 'null') {
            return 'none';
        }
        if (expr.k === 'name') {
            bound = boundVar(env, expr.name);
            if (bound) {
                return bound.lean;
            }
            if (types[expr.name]) {
                return collection(types, scopeType, expr.name, env.model);
            }
            throw new Error('Unknown name "' + expr.name + '".');
        }
        if (expr.k === 'not') {
            return '!(' + translateExpr(expr.expr, env, types, scopeType) + ')';
        }
        if (expr.k === 'attr') {
            if (expr.name === 'parent') {
                return '(parentOf ' + fcoView(expr.expr, env, types, scopeType) + ')';
            }
            if (expr.name === 'children') {
                return '(' + fcoView(expr.expr, env, types, scopeType) + ')._containment';
            }
            if (expr.name === 'siblings') {
                return siblingNodes(expr.expr, env, types, scopeType);
            }
            assertPlainPointer(expr, env, types);
            assertMember(expr.expr, 'attributes', expr.name, env, types);
            if (optionValued(expr.expr)) {
                return '((' + translateExpr(expr.expr, env, types, scopeType) + ').map fun _t => _t.' +
                    leanIdent(expr.name) + ')';
            }
            return '(' + translateExpr(expr.expr, env, types, scopeType) + ').' + leanIdent(expr.name);
        }
        if (expr.k === 'ptr') {
            assertPlainPointer(expr, env, types);
            assertMember(expr.expr, 'pointers', expr.name, env, types);
            if (optionValued(expr.expr)) {
                return '((' + translateExpr(expr.expr, env, types, scopeType) + ').bind fun _t => _t.' +
                    leanIdent(expr.name) + ')';
            }
            return '(' + translateExpr(expr.expr, env, types, scopeType) + ').' + leanIdent(expr.name);
        }
        if (expr.k === 'set') {
            if (!expr.index || expr.index.k !== 'str') {
                throw new Error('A set access needs a set name.');
            }
            assertPlainPointer(expr, env, types);
            assertMember(expr.expr, 'sets', expr.index.v, env, types);
            if (optionValued(expr.expr)) {
                return '(((' + translateExpr(expr.expr, env, types, scopeType) + ').map fun _t => _t.' +
                    leanIdent(expr.index.v) + ').getD [])';
            }
            return '(' + translateExpr(expr.expr, env, types, scopeType) + ').' + leanIdent(expr.index.v);
        }
        if (expr.k === 'call') {
            if (constraintCheck.REPLACED[expr.name]) {
                throw new Error(constraintCheck.notInLean(expr.name));
            }
            if (expr.name === 'pointingTo') {
                return pointingTo(expr, env, types, scopeType);
            }
            if (expr.name === 'reachableStd' || expr.name === 'reachableBy') {
                return '(decide ' + reachProp(expr, env, types, scopeType) + ')';
            }
            if (helpers[expr.name]) {
                return helpers[expr.name].returns === 'Prop' ? '(decide ' + helperCall(expr, env, types, scopeType) + ')' :
                    helperCall(expr, env, types, scopeType);
            }
            if (expr.name === 'parent' || expr.name === 'children') {
                throw new Error('Write x.' + expr.name + ' instead of ' + expr.name + '(x).');
            }
            if (expr.name === 'descendants') {
                return descendantsCollection(descendantsArg(expr), env.model, descendantsBelow(expr), env, scopeType);
            }
            if (expr.name === 'unique') {
                return '(decide ' + uniqueProp(expr, env, types, scopeType) + ')';
            }
            if (expr.name === 'supported') {
                return '(decide ' + supportedProp(expr, env, types, scopeType) + ')';
            }
            if (expr.name === 'isSet') {
                return isSetTerm(expr, env, types, scopeType);
            }
            if (TEXT_FUNCTIONS[expr.name]) {
                return textCall(expr, env, types, scopeType);
            }
            args = expr.args.map(function (arg) {
                return translateExpr(arg, env, types, scopeType);
            });
            if (expr.name === 'count') {
                return '(' + args[0] + ').length';
            }
            if (expr.name === 'isEmpty') {
                return '(' + args[0] + ').isEmpty';
            }
            throw new Error('Unknown function "' + expr.name + '".');
        }
        if (expr.k === 'quant') {
            return translateQuant(expr, env, types, scopeType);
        }
        if (expr.k === 'always') {
            throw new Error(ALWAYS_FORM);
        }
        if (expr.k === 'bin') {
            left = translateExpr(expr.left, env, types, scopeType);
            if (expr.op === 'implies') {
                right = translateExpr(expr.right, env, types, scopeType);
                return '(!(' + left + ') || (' + right + '))';
            }
            if ((expr.op === '==' || expr.op === '!=') &&
                    (expr.left.k === 'null' || expr.right.k === 'null')) {
                return nullCompare(expr, env, types, scopeType);
            }
            if (expr.op === 'in' || expr.op === '==' || expr.op === '!=') {
                owner = byIds(expr, env, types, scopeType);
                if (owner) {
                    return expr.op === 'in' ? owner.right + '.contains ' + owner.left :
                        '(' + owner.left + ' ' + expr.op + ' ' + owner.right + ')';
                }
            }
            if (looksOptionalNone(expr) && optionValued(expr.left) !== optionValued(expr.right)) {
                if (expr.op !== '==' && expr.op !== '!=') {
                    throw new Error('Lean check cannot order a value read through a pointer; ' +
                        'compare it with == or != instead.');
                }
                // A value read through a pointer is an Option: compare it with `some` of the other side.
                right = translateExpr(expr.right, env, types, scopeType);
                if (optionValued(expr.left)) {
                    right = '(some ' + right + ')';
                } else {
                    left = '(some ' + left + ')';
                }
                return '(' + left + ' ' + expr.op + ' ' + right + ')';
            }
            right = translateExpr(expr.right, env, types, scopeType);
            if (expr.op === 'and') {
                return '(' + left + ' && ' + right + ')';
            }
            if (expr.op === 'or') {
                return '(' + left + ' || ' + right + ')';
            }
            if (expr.op === '==') {
                return '(' + left + ' == ' + right + ')';
            }
            if (expr.op === '!=') {
                return '(' + left + ' != ' + right + ')';
            }
            if (expr.op === 'in') {
                return '(' + right + ').contains ' + left;
            }
            if (expr.op === '<' || expr.op === '>' || expr.op === '<=' || expr.op === '>=') {
                return '(' + left + ' ' + expr.op + ' ' + right + ')';
            }
            throw new Error('Unknown operator "' + expr.op + '".');
        }
        throw new Error('Cannot translate this expression to Lean.');
    }

    /**
     * Node identity stated with ids, for the comparisons Lean cannot type as they are: a node against
     * a set or pointer that may hold several concepts, or that holds ids. Null for any other
     * comparison.
     */
    function byIds(expr, env, types, scopeType) {
        // `x.parent` may be of any concept.
        function parentId(side) {
            return side.k === 'attr' && side.name === 'parent' ?
                '(parentOf ' + fcoView(side.expr, env, types, scopeType) + ')' : null;
        }
        function nodeId(side) {
            var bound = side.k === 'name' ? boundVar(env, side.name) : null;
            return bound ? {term: bound.lean + '._id', typeName: bound.typeName} : null;
        }
        // The ids in a set of a bound node, or at the end of its pointer.
        function idsOf(side, kind, name, node) {
            var bound = side.expr && side.expr.k === 'name' ? boundVar(env, side.expr.name) : null;
            var targets = null;
            var field;
            if (!bound) {
                return null;
            }
            inherited(types, bound.typeName, kind).forEach(function (item) {
                if (item.name === name) {
                    targets = (kind === 'sets' ? item.memberTypes : item.targetTypes) || [];
                }
            });
            if (!targets) {
                return null;
            }
            field = bound.lean + '.' + leanIdent(name);
            if (holdsIds(types, declaringType(types, bound.typeName, kind, name), targets)) {
                return field;
            }
            return targets.length === 1 && targets[0] === node.typeName ? null :
                '(' + field + '.map fun e => e._id)';
        }
        var left = nodeId(expr.left);
        var right = nodeId(expr.right);
        var ids;
        if (expr.op === 'in' && left && expr.right.k === 'attr' && expr.right.name === 'children') {
            return {left: left.term, right: fcoView(expr.right.expr, env, types, scopeType) + '._containment'};
        }
        if (expr.op === 'in' && left && expr.right.k === 'attr' && expr.right.name === 'siblings') {
            return {left: left.term, right: '(' + siblingNodes(expr.right.expr, env, types, scopeType) + '.map fun _s => _s._id)'};
        }
        if (expr.op === 'in') {
            ids = left && expr.right.k === 'set' && expr.right.index && expr.right.index.k === 'str' &&
                idsOf(expr.right, 'sets', expr.right.index.v, left);
            return ids ? {left: left.term, right: ids} : null;
        }
        if (right && parentId(expr.left)) {
            return {left: parentId(expr.left), right: 'some ' + right.term};
        }
        if (left && parentId(expr.right)) {
            return {left: parentId(expr.right), right: 'some ' + left.term};
        }
        if (right && expr.left.k === 'ptr') {
            ids = idsOf(expr.left, 'pointers', expr.left.name, right);
            return ids ? {left: ids, right: 'some ' + right.term} : null;
        }
        if (left && expr.right.k === 'ptr') {
            ids = idsOf(expr.right, 'pointers', expr.right.name, left);
            return ids ? {left: ids, right: 'some ' + left.term} : null;
        }
        return null;
    }

    // Lean types whose `==` agrees with `=`, so a comparison can be stated as a proposition.
    var PROP_EQ_TYPES = {String: true, Int: true, Nat: true, Bool: true};

    function attributeType(expr, env, types) {
        var bound;
        var found = null;
        if (optionValued(expr.expr)) {
            return null;        // An Option: there may be no target.
        }
        if (expr.name === 'name') {
            return 'String';
        }
        bound = expr.expr && expr.expr.k === 'name' ? boundVar(env, expr.expr.name) : null;
        if (!bound) {
            return null;
        }
        inherited(types, bound.typeName, 'attributes').forEach(function (attribute) {
            if (attribute.name === expr.name) {
                found = attribute.leanType || 'String';
            }
        });
        return found;
    }

    // The Lean type of a value expression, when it is a plain value we can compare with `=`.
    function valueType(expr, env, types) {
        if (!expr) {
            return null;
        }
        if (expr.k === 'str') {
            return 'String';
        }
        if (expr.k === 'num') {
            return Number.isInteger(expr.v) ? 'Nat' : 'Float';
        }
        if (expr.k === 'bool') {
            return 'Bool';
        }
        if (expr.k === 'attr' && expr.name !== 'parent' && expr.name !== 'children') {
            return attributeType(expr, env, types);
        }
        if (expr.k === 'call' && expr.name === 'count') {
            return 'Nat';
        }
        if (expr.k === 'call' && TEXT_FUNCTIONS[expr.name] && VALUE_TYPES[TEXT_FUNCTIONS[expr.name]]) {
            return TEXT_FUNCTIONS[expr.name];
        }
        if (expr.k === 'name' && boundVar(env, expr.name) && VALUE_TYPES[boundVar(env, expr.name).typeName]) {
            // A variable over a list of values, such as csvToStrings(...).
            return boundVar(env, expr.name).typeName;
        }
        if (expr.k === 'call' && helpers[expr.name] && VALUE_TYPES[helpers[expr.name].returns]) {
            return helpers[expr.name].returns;
        }
        return null;
    }

    function comparable(expr, env, types) {
        var left = valueType(expr.left, env, types);
        var right = valueType(expr.right, env, types);
        if (!left || !right || !PROP_EQ_TYPES[left] || !PROP_EQ_TYPES[right]) {
            return false;
        }
        // Nat literals compare with Int attributes; otherwise the types must match.
        return left === right || (left === 'Nat' && right === 'Int') || (left === 'Int' && right === 'Nat');
    }

    // A constraint as a proposition: the statement Lean proves for the model. Connectives and
    // quantifiers become ∧ ∨ ¬ → ∀ ∃; comparisons of strings and numbers become = ≠ < ≤.
    // Anything else (node identity, null checks, membership, floats) is stated as
    // `(boolean expression) = true`, which is still decidable but less readable.
    function translateProp(expr, env, types, scopeType) {
        var left;
        var right;
        if (expr.k === 'bool') {
            // ALC has concepts named True and False, which would be found first.
            return expr.v ? '_root_.True' : '_root_.False';
        }
        if (expr.k === 'not') {
            return '¬(' + translateProp(expr.expr, env, types, scopeType) + ')';
        }
        if (expr.k === 'quant') {
            return translateQuantProp(expr, env, types, scopeType);
        }
        if (expr.k === 'runs') {
            return runsProp(expr, env, types, scopeType);
        }
        if (expr.k === 'call' && expr.name === 'unique') {
            return uniqueProp(expr, env, types, scopeType);
        }
        if (expr.k === 'call' && expr.name === 'supported') {
            return supportedProp(expr, env, types, scopeType);
        }
        if (expr.k === 'call' && (expr.name === 'reachableStd' || expr.name === 'reachableBy')) {
            return reachProp(expr, env, types, scopeType);
        }
        if (expr.k === 'call' && helpers[expr.name] && helpers[expr.name].returns === 'Prop') {
            return helperCall(expr, env, types, scopeType);
        }
        if (expr.k === 'bin') {
            if (expr.op === 'and' || expr.op === 'or' || expr.op === 'implies') {
                left = translateProp(expr.left, env, types, scopeType);
                right = translateProp(expr.right, env, types, scopeType);
                return '(' + left + ' ' + {and: '∧', or: '∨', implies: '→'}[expr.op] + ' ' + right + ')';
            }
            if (expr.op === 'in' || expr.op === '==' || expr.op === '!=') {
                left = byIds(expr, env, types, scopeType);
                if (left) {
                    return '(' + left.left + ' ' + {in: '∈', '==': '=', '!=': '≠'}[expr.op] + ' ' + left.right + ')';
                }
            }
            if (['==', '!=', '<', '>', '<=', '>='].indexOf(expr.op) !== -1 && comparable(expr, env, types)) {
                left = translateExpr(expr.left, env, types, scopeType);
                right = translateExpr(expr.right, env, types, scopeType);
                return '(' + left + ' ' + {'==': '=', '!=': '≠', '<': '<', '>': '>', '<=': '≤', '>=': '≥'}[expr.op] +
                    ' ' + right + ')';
            }
        }
        return '(' + wrapped(translateExpr(expr, env, types, scopeType)) + ' = true)';
    }

    // The concept of a collection's elements: `T` (the scope's T children) or `descendants(T)`.
    function collectionElementType(expr, types, scopeType) {
        if (expr && expr.k === 'call' && expr.name === 'descendants') {
            return descendantsArg(expr);
        }
        if (expr && expr.k === 'name' && types[expr.name]) {
            return quantDomain({domain: expr.name, within: 'children'}, types, scopeType, '_').elementType;
        }
        return null;
    }

    // unique(collection, attribute): no two elements share a value of the attribute. Stated
    // with List.Nodup, which Lean decides for strings, integers and booleans.
    function uniqueProp(expr, env, types, scopeType) {
        var attr = expr.args[1];
        var attrName = attr && (attr.k === 'name' || attr.k === 'str') ? (attr.name || attr.v) : null;
        var elementType = collectionElementType(expr.args[0], types, scopeType);
        var attrType = null;
        if (expr.args.length !== 2 || !attrName) {
            throw new Error('unique takes a collection and an attribute, as in unique(Requirement, Id).');
        }
        if (!elementType) {
            throw new Error('unique needs a concept or descendants(Concept) as its collection.');
        }
        if (attrName === 'name') {
            attrType = 'String';
        }
        inherited(types, elementType, 'attributes').forEach(function (attribute) {
            if (attribute.name === attrName) {
                attrType = attribute.leanType || 'String';
            }
        });
        if (!attrType) {
            throw new Error('\'' + attrName + '\' is not an attribute of ' + elementType + '.');
        }
        if (!PROP_EQ_TYPES[attrType]) {
            throw new Error('unique cannot compare ' + attrType + ' values (' + elementType + '.' + attrName + ').');
        }
        return '(List.Nodup ((' + translateExpr(expr.args[0], env, types, scopeType) + ').map fun e => e.' +
            leanIdent(attrName) + '))';
    }

    // What offenders names for `supported`: the argument, the number no node has, and the numbers of the elements asked about.
    var SUPPORT_FAULTS = /^\((\([^()]* checkedModel\))\.faults (\(_Numbered\.missing [^()]*\)) (.*)\)\.map fun i => \(_fco i\)\._id\.guid$/;

    /**
     * Lean terms that list the ids of the elements for which a constraint does not hold: the
     * elements of a `forall` whose body is false, and the elements of a `unique` that share their
     * value. Empty when no element can be named, as for `exists`. The check prints them;
     * verdictModule then states them in a theorem.
     */
    function offenders(expr, env, types, scopeType) {
        var domain;
        var next;
        var body;
        var list;
        var attr;
        var element;
        if (expr.k === 'bin' && expr.op === 'and') {
            return offenders(expr.left, env, types, scopeType)
                .concat(offenders(expr.right, env, types, scopeType));
        }
        if (expr.k === 'quant' && expr.q === 'forall') {
            domain = quantDomain(expr, types, scopeType, env.model, env);
            if (!types[domain.elementType]) {
                return [];
            }
            next = {model: env.model, vars: Object.create(env.vars)};
            next.vars[expr.variable] = {lean: leanIdent(expr.variable), typeName: domain.elementType};
            // With its type: without it Lean cannot tell what x.parent is, and the elements would go unnamed.
            element = '(' + leanIdent(expr.variable) + ' : ' + leanIdent(domain.elementType) + ')';
            if (expr.body.k === 'quant' && expr.body.q === 'forall') {
                // Name the inner elements, which are what fails.
                list = expr.condition ? '(' + domain.list + '.filter fun ' + element + ' => decide ' +
                    wrapped(translateProp(expr.condition, next, types, scopeType)) + ')' : domain.list;
                return offenders(expr.body, next, types, scopeType).map(function (ids) {
                    var support = SUPPORT_FAULTS.exec(ids);
                    if (support) {
                        // One list of faults for all of them: an item reached from two places is named once.
                        return '(' + support[1] + '.faults ' + support[2] + ' (' + list + '.flatMap fun ' + element + ' => ' +
                            support[3] + ')).map fun i => (_fco i)._id.guid';
                    }
                    return '(' + list + '.flatMap fun ' + element + ' => ' + ids + ')';
                });
            }
            body = translateProp(expr.body, next, types, scopeType);
            if (expr.condition) {
                body = '(' + translateProp(expr.condition, next, types, scopeType) + ' → ' + body + ')';
            }
            list = '((' + domain.list + ').filter fun ' + element + ' => !decide ' +
                wrapped(body) + ')';
            if (expr.body.k === 'call' && expr.body.name === 'supported') {
                // All of them, not only those without support: `faults` finds the support of all at once.
                list = expr.condition ? '((' + domain.list + ').filter fun ' + element + ' => decide ' +
                    wrapped(translateProp(expr.condition, next, types, scopeType)) + ')' : '(' + domain.list + ')';
                // Name where the support breaks off, not every claim above that place.
                return ['((' + supportName(supportArgs(expr.body)) + ' checkedModel).faults (_Numbered.missing ' +
                    leanIdent(scopeType) + ') (' + list + '.map fun e => _numberOf ' + leanIdent(scopeType) +
                    ' e._id)).map fun i => (_fco i)._id.guid'];
            }
            return [list + '.map fun e => e._id.guid'];
        }
        if (expr.k === 'runs') {
            return [runsOffenders(expr, env, types, scopeType)];
        }
        if (expr.k === 'call' && expr.name === 'unique') {
            attr = 'e.' + leanIdent(expr.args[1].name || expr.args[1].v);
            list = wrapped(translateExpr(expr.args[0], env, types, scopeType));
            return ['(' + list + '.filter fun e => (' + list + '.filter fun o => ' +
                attr.replace('e.', 'o.') + ' == ' + attr + ').length > 1).map fun e => e._id.guid'];
        }
        return [];
    }

    /*
     * The ids to name when a rule about runs is broken. `always P` and `never P`: the states that a run reaches and that break it.
     * `eventually P`: where runs escape it (Runs.escapesAt), a state where a run stops or the states of a circle that avoids P.
     */
    function runsOffenders(expr, env, types, scopeType) {
        var parts = runsParts(expr, env, types, scopeType);
        var state = '(' + parts.variable + ' : ' + leanIdent(parts.decl.state.of) + ')';
        if (!parts.eventually) {
            return '(let _at := ' + RUNS + 'alwaysAt ' + parts.graph + ' ' + parts.starts + ' ' + parts.settings + '; (' + parts.stateL +
                '.filter fun ' + state + ' => _at.contains ' + parts.variable + '._id.key && !decide ' + wrapped(parts.body) +
                ').map fun e => e._id.guid)';
        }
        return '(let _at := ' + RUNS + 'escapesAt ' + parts.graph + ' ' + parts.starts + ' ' + parts.settings + ' (fun _k => decide ' +
            wrapped(parts.predBody) + '); ((' + parts.stateL + '.filter fun (_e : ' + leanIdent(parts.decl.state.of) +
            ') => _at.contains _e._id.key).map fun e => e._id.guid) ++ ((' + parts.startL + '.filter fun (_e : ' +
            leanIdent(parts.decl.start) + ') => _at.contains _e._id.key && !(' + parts.stateL + '.any fun _o => _o._id.key == _e._id.key)).map fun e => e._id.guid))';
    }

    // The term in parentheses, unless one pair already encloses all of it.
    function wrapped(term) {
        var depth = 0;
        var i;
        if (term.charAt(0) === '(' && term.charAt(term.length - 1) === ')') {
            for (i = 0; i < term.length; i += 1) {
                depth += term.charAt(i) === '(' ? 1 : term.charAt(i) === ')' ? -1 : 0;
                if (depth === 0 && i < term.length - 1) {
                    break;
                }
            }
            if (i === term.length) {
                return term;
            }
        }
        return '(' + term + ')';
    }

    function translateQuantProp(expr, env, types, scopeType) {
        var leanVar = leanIdent(expr.variable);
        var domain = quantDomain(expr, types, scopeType, env.model, env);
        var next = {
            model: env.model,
            vars: Object.create(env.vars)
        };
        next.vars[expr.variable] = {lean: leanVar, typeName: domain.elementType};
        var list = domain.list;
        var body = translateProp(expr.body, next, types, scopeType);
        if (expr.condition) {
            var cond = translateProp(expr.condition, next, types, scopeType);
            body = expr.q === 'forall' ? '(' + cond + ' → ' + body + ')' : '(' + cond + ' ∧ ' + body + ')';
        }
        if (expr.q === 'one') {
            return '(WebGMELean.ExactlyOne ' + list + ' fun ' + leanVar + ' => ' + body + ')';
        }
        return '(' + (expr.q === 'forall' ? '∀ ' : '∃ ') + leanVar + ' ∈ ' + list + ', ' + body + ')';
    }

    // Pointer fields are Options (docs/lean-encoding.md), so a value read through a pointer is one too.
    function optionValued(expr) {
        if (!expr) {
            return false;
        }
        if (expr.k === 'ptr') {
            return true;
        }
        return expr.k === 'attr' && expr.name !== 'parent' && expr.name !== 'children' && optionValued(expr.expr);
    }

    function looksOptionalNone(expr) {
        return optionValued(expr.left) || optionValued(expr.right);
    }

    function boundVar(env, name) {
        var scope = env && env.vars;
        while (scope && scope !== Object.prototype) {
            if (Object.prototype.hasOwnProperty.call(scope, name)) {
                return scope[name];
            }
            scope = Object.getPrototypeOf(scope);
        }
        return null;
    }

    // `x->p == null` asks whether the pointer is set at all, which `_pointers` records even when
    // the target lies outside the checked model. Through another pointer (`x->p->q`), only targets
    // inside the model are known, so the Option itself is tested.
    function nullCompare(expr, env, types, scopeType) {
        var valueExpr = expr.left.k === 'null' ? expr.right : expr.left;
        var isSet;
        if (valueExpr.k === 'ptr' && !optionValued(valueExpr.expr)) {
            isSet = '((' + translateExpr(valueExpr.expr, env, types, scopeType) + ')._pointers.any fun p => p.1 == ' +
                leanString(valueExpr.name) + ')';
        } else {
            isSet = '(' + translateExpr(valueExpr, env, types, scopeType) + ').isSome';
        }
        return expr.op === '!=' ? isSet : '!' + isSet;
    }

    // `isSet(x->p)`: the pointer is set, to a target or to null. Only an unset pointer is not.
    function isSetTerm(expr, env, types, scopeType) {
        var arg = expr.args[0];
        var owner;
        var test;
        if (expr.args.length !== 1 || !arg || arg.k !== 'ptr') {
            throw new Error('isSet takes one pointer, as in isSet(x->p).');
        }
        translateExpr(arg, env, types, scopeType);
        test = function (node) {
            return '(' + node + '._pointers.any (fun p => p.1 == ' + leanString(arg.name) + ') || ' +
                node + '._nullPointers.contains ' + leanString(arg.name) + ')';
        };
        owner = translateExpr(arg.expr, env, types, scopeType);
        if (optionValued(arg.expr)) {
            return '((' + owner + ').any fun _n => ' + test('_n') + ')';
        }
        return test('(' + owner + ')');
    }

    function translateQuant(expr, env, types, scopeType) {
        if (expr.q === 'one') {
            return '(decide ' + translateQuantProp(expr, env, types, scopeType) + ')';
        }
        var leanVar = leanIdent(expr.variable);
        var domain = quantDomain(expr, types, scopeType, env.model, env);
        var next = {
            model: env.model,
            vars: Object.create(env.vars)
        };
        next.vars[expr.variable] = {lean: leanVar, typeName: domain.elementType};
        var list = domain.list;
        var body = translateExpr(expr.body, next, types, scopeType);
        if (expr.condition) {
            var cond = translateExpr(expr.condition, next, types, scopeType);
            if (expr.q === 'forall') {
                body = '(!(' + cond + ') || (' + body + '))';
            } else {
                body = '((' + cond + ') && (' + body + '))';
            }
        }
        var method = expr.q === 'forall' ? 'all' : 'any';
        return '(' + list + ').' + method + ' fun ' + leanVar + ' => ' + body;
    }

    function literal(attribute, value) {
        if (value === undefined || value === null || value === '') {
            if (attribute.leanType === 'Int' || attribute.leanType === 'Float') {
                return '0';
            }
            if (attribute.leanType === 'Bool') {
                return 'false';
            }
            return '""';
        }
        if (attribute.leanType === 'Bool') {
            return value === true || value === 'true' ? 'true' : 'false';
        }
        if (attribute.leanType === 'Int' || attribute.leanType === 'Float') {
            return String(value);
        }
        return leanString(value);
    }

    // A pointer field: the target when it is in the checked model, else none. An unset pointer and
    // one whose target lies outside the model both read as none; `_pointers` tells them apart.
    function pointerFieldTerm(pointer, target, nodesById, types) {
        if (target && pointer.holdsIds) {
            return '(some ' + idTerm(target) + ')';
        }
        if (!target || !nodesById[target] || !allowedTarget(types, nodesById[target].metaType, pointer.targetTypes)) {
            return 'none';
        }
        return '(some ' + pointerTerm(pointer, target, nodesById, types) + ')';
    }

    // A WebGME path as a number: its characters are the bytes, so different paths give different numbers.
    // In hexadecimal, two digits are one character: "/2" is 0x2f32.
    // A node's id in Lean is its GUID, a 128-bit number: it stays with the node from one version of the project to the
    // next, and a path does not. `guids` maps each path of the run to its GUID as 32 hex digits (setGuids).
    var guids = {};

    function guidHex(guid) {
        var hex = String(guid || '').replace(/-/g, '').toLowerCase();
        if (!/^[0-9a-f]{32}$/.test(hex)) {
            throw new Error('"' + guid + '" is not a GUID.');
        }
        return hex;
    }

    // As WebGME writes a GUID, and as Lean prints one (`_NodeId.guid`).
    function guidText(guid) {
        var hex = guidHex(guid);
        return hex.substr(0, 8) + '-' + hex.substr(8, 4) + '-' + hex.substr(12, 4) + '-' + hex.substr(16, 4) + '-' + hex.substr(20);
    }

    // The GUIDs of the nodes, and of nodes outside the checked part that the model names (options.guids).
    function setGuids(nodes, more) {
        guids = {};
        Object.keys(more || {}).forEach(function (path) {
            guids[path] = guidHex(more[path]);
        });
        nodes.forEach(function (node) {
            if (node.guid) {
                guids[node.id] = guidHex(node.guid);
            }
        });
    }

    function idHex(id) {
        if (!Object.prototype.hasOwnProperty.call(guids, id)) {
            throw new Error('No GUID is known for the node ' + (id || '/') + '.');
        }
        return guids[id];
    }

    function idNumber(id) {
        return '0x' + idHex(id);
    }

    function idTerm(id) {
        return '⟨' + idNumber(id) + '⟩';
    }

    function pathsOfGuids() {
        var paths = {};
        Object.keys(guids).forEach(function (path) {
            paths[guidText(guids[path])] = path;
        });
        return paths;
    }

    // The target as a value of the pointer's or set's declared type. A target whose type is a subtype of one of
    // several declared types goes in as that declared type.
    function pointerTerm(pointer, target, nodesById, types) {
        var node = nodesById[target];
        if (pointer.holdsIds) {
            return idTerm(target);
        }
        if (!node) {
            throw new Error('A member of set "' + pointer.name + '" lies outside the checked model.');
        }
        var term = defName(node.id);
        var declared = pointer.targetTypes && pointer.targetTypes[0];
        if (pointer.targetTypes && pointer.targetTypes.length > 1) {
            var host = typeChain(types, node.metaType).filter(function (name) {
                return pointer.targetTypes.indexOf(name) !== -1;
            })[0] || node.metaType;
            if (host !== node.metaType) {
                term = '(' + term + ' : ' + leanIdent(host) + ')';
            }
            term = '(.' + ctorIdent(host) + ' ' + term + ')';
        } else if (declared && node.metaType !== declared) {
            term = '(' + term + ' : ' + leanIdent(declared) + ')';
        }
        return term;
    }

    function containmentTerm(child, scopeType, types) {
        var contained = containedNames(types, scopeType);
        var host = child.metaType;
        var chain;
        var index;
        if (!contained[host]) {
            chain = typeChain(types, child.metaType);
            for (index = 1; index < chain.length; index += 1) {
                if (contained[chain[index]]) {
                    host = chain[index];
                    break;
                }
            }
        }
        if (!contained[host]) {
            throw new Error(child.metaType + ' cannot be stored in ' + scopeType + '.');
        }
        var term = defName(child.id);
        if (child.metaType !== host) {
            term = '(' + term + ' : ' + leanIdent(host) + ')';
        }
        return '.' + ctorIdent(host) + ' ' + term;
    }

    function nodeTerm(node, rootId) {
        return node.id === rootId ? 'checkedModel' : defName(node.id);
    }

    // Lean takes a list literal of more than 64 items apart in a way that makes it postpone every ⟨...⟩
    // in it, and a hundred of them exhaust its work limit. Short lists joined by ++ do not.
    function listTerm(terms) {
        var parts = [];
        var start;
        for (start = 0; start === 0 || start < terms.length; start += LIST_PART) {
            parts.push('[' + terms.slice(start, start + LIST_PART).join(', ') + ']');
        }
        return parts.join(' ++ ');
    }

    function emitNode(node, nodesById, types, rootId, parentOf) {
        var name = nodeTerm(node, rootId);
        var parentId = parentOf[node.id];
        var childIds = node.children || [];
        var lines = ['def ' + name + ' : ' + leanIdent(node.metaType) + ' := {'];
        lines.push('  _id := ' + idTerm(node.id) + '  -- ' + (node.id === '' ? '/' : node.id));
        lines.push('  _type := .' + ctorIdent(node.metaType));
        lines.push('  name := ' + leanString(node.name || ''));
        lines.push('  _parent := ' + (parentId
            ? 'some ' + idTerm(parentId)
            : 'none'));
        lines.push('  _containment := ' + listTerm(childIds.map(function (childId) {
            return idTerm(childId);
        })));
        // Every pointer the node has with a target, wherever the target is. `!= null` reads this.
        lines.push('  _pointers := [' + Object.keys(node.pointers || {}).sort().filter(function (name) {
            return !!node.pointers[name];
        }).map(function (name) {
            var targetId = node.pointers[name];
            return '(' + leanString(name) + ', ' + idTerm(targetId) + ')';
        }).join(', ') + ']');
        // WebGME tells a pointer set to null (getPointerPath gives null) from an unset one (undefined).
        // `isSet` reads this; `== null` does not, so null and unset both have no target.
        var nullNames = Object.keys(node.pointers || {}).sort().filter(function (name) {
            return node.pointers[name] === null;
        });
        if (nullNames.length) {
            lines.push('  _nullPointers := [' + nullNames.map(leanString).join(', ') + ']');
        }
        inherited(types, node.metaType, 'attributes').forEach(function (attribute) {
            if (attribute.name === 'name') {
                return;
            }
            lines.push('  ' + leanIdent(attribute.name) + ' := ' +
                literal(attribute, node.attributes && node.attributes[attribute.name]));
        });
        inherited(types, node.metaType, 'pointers').forEach(function (pointer) {
            var owner = declaringType(types, node.metaType, 'pointers', pointer.name);
            lines.push('  ' + leanIdent(pointer.name) + ' := ' + pointerFieldTerm({
                name: pointer.name,
                targetTypes: pointer.targetTypes || [],
                holdsIds: holdsIds(types, owner, pointer.targetTypes)
            }, node.pointers && node.pointers[pointer.name], nodesById, types));
        });
        inherited(types, node.metaType, 'sets').forEach(function (set) {
            var members = (node.sets && node.sets[set.name]) || [];
            var owner = declaringType(types, node.metaType, 'sets', set.name);
            var terms = members.map(function (memberId) {
                return pointerTerm({
                    name: set.name,
                    targetTypes: set.memberTypes || [],
                    holdsIds: holdsIds(types, owner, set.memberTypes)
                }, memberId, nodesById, types);
            });
            lines.push('  ' + leanIdent(set.name) + ' := ' + listTerm(terms));
        });
        lines.push('}');
        return lines.join('\n');
    }

    // Defines each node after the nodes it embeds by value. `embeds(node, kind, name)` says whether a
    // pointer or set holds values (true) or ids, which need no order.
    function orderNodes(nodes, embeds) {
        var byId = {};
        var pending = {};
        nodes.forEach(function (node) {
            byId[node.id] = node;
            pending[node.id] = true;
        });
        var ordered = [];
        var guard = 0;
        function ready(node) {
            var deps = [];
            Object.keys(node.pointers || {}).forEach(function (name) {
                if (node.pointers[name] && (!embeds || embeds(node, 'pointers', name))) {
                    deps.push(node.pointers[name]);
                }
            });
            Object.keys(node.sets || {}).forEach(function (name) {
                if (embeds && !embeds(node, 'sets', name)) {
                    return;
                }
                (node.sets[name] || []).forEach(function (memberId) {
                    deps.push(memberId);
                });
            });
            return deps.every(function (id) {
                return !pending[id];
            });
        }
        while (Object.keys(pending).length && guard < nodes.length + 2) {
            var progressed = false;
            Object.keys(pending).forEach(function (id) {
                if (ready(byId[id])) {
                    ordered.push(byId[id]);
                    delete pending[id];
                    progressed = true;
                }
            });
            if (!progressed) {
                throw new Error('The model has a cycle, so Lean cannot embed it by value.');
            }
            guard += 1;
        }
        return ordered;
    }


    // The order of the numbers: GUIDs have 32 hex digits, so text order is number order.
    function idCompare(a, b) {
        var x = idHex(a);
        var y = idHex(b);
        return x < y ? -1 : x > y ? 1 : 0;
    }

    // The explanation for a generated self-check, or null. `_kids_faithful_64` is one block.
    // Marks the lines that list the elements breaking a constraint in Lean's output.
    var OFFENDING = '_offending';
    var OFFENDING_SHOWN = 10;

    // Lean's words when it stops at a limit rather than at a mistake. Only the memory limit is a setting of the server
    // (config.plugin.CheckWithLean.memoryMB); the others have messages of their own (undecided).
    var RESOURCE_LIMIT = /excessive memory consumption|maximum recursion depth|deterministic timeout|\(kernel\) deep recursion/;
    var MEMORY_LIMIT = /excessive memory consumption/;

    // Did Lean stop at one of its limits somewhere in this output? Then what it was proving is not decided.
    function stoppedAtLimit(text) {
        return RESOURCE_LIMIT.test(String(text || ''));
    }

    function generatorCheck(name) {
        return GENERATOR_CHECKS[String(name).replace(/^(_kids_faithful|_number_faithful|_ptr_faithful)_\d+$/, '$1')] || null;
    }

    // Every lookup is a search tree that is data. A nested `if` would do the same, but the kernel copies all of it for
    // each lookup, which takes a model of thousands of nodes beyond any memory. Nothing is trusted here: an
    // id found in a tree is compared with the id of the node itself, and the numbered tables have their own checks.
    var TREE_PRELUDE = [
        '-- A search tree. Each key is larger than those to its left and smaller than those to its right.',
        'inductive _Tree (value : Type) where',
        '  | nil',
        '  | node (key : Nat) (item : value) (left right : _Tree value)',
        '',
        'def _Tree.find {value : Type} : _Tree value → Nat → Option value',
        '  | .nil, _ => none',
        '  | .node key item left right, i =>',
        '    bif i.blt key then left.find i else bif key.blt i then right.find i else some item',
        ''
    ];

    var TREE_PART = 128;

    // The tree for `cases`, which are [key, value] pairs, as a definition called `name`. A key is a node number, or a path,
    // which stands for the number of its GUID. Large trees are cut into definitions of their own: one term with
    // thousands of nodes overflows the stack of Lean's compiler.
    function treeDef(name, valueType, cases) {
        var sorted = cases.slice().sort(function (a, b) {
            return typeof a[0] === 'number' ? a[0] - b[0] : idCompare(a[0], b[0]);
        });
        var parts = [];
        function define(suffix, term) {
            parts.push('def ' + name + suffix + ' : _Tree ' + valueType + ' :=\n  ' + term);
            return name + suffix;
        }
        // `within`: already in a part of its own, so not cut again.
        function build(from, to, pad, within) {
            var mid = Math.floor((from + to) / 2);
            if (from === to) {
                return '.nil';
            }
            if (!within && to - from <= TREE_PART) {
                return define('_' + from, build(from, to, '  ', true));
            }
            return '.node ' + (typeof sorted[mid][0] === 'number' ? sorted[mid][0] : idNumber(sorted[mid][0])) + ' ' +
                sorted[mid][1] + [build(from, mid, pad + '  ', within), build(mid + 1, to, pad + '  ', within)].map(function (part) {
                    return part.charAt(0) === '.' && part !== '.nil' ? '\n' + pad + '  (' + part + ')' : ' ' + part;
                }).join('');
        }
        define('', build(0, sorted.length, '  ', sorted.length <= TREE_PART));
        return parts.join('\n\n') + '\n\n';
    }

    function idKey(node) {
        return node.id;
    }

    function emitResolve(nodes, rootId) {
        return treeDef('_byId', 'FCO', nodes.map(function (node) {
            return [idKey(node), nodeTerm(node, rootId) + '.toFCO'];
        })) + 'def resolve (id : _NodeId) : Option _Type :=\n' +
            '  ((_byId.find id.key).filter fun e => e._id == id).map fun e => e._type';
    }

    // Each pointer is written twice: as a typed field and in `_pointers`. `_ptr_faithful_N` proves the two
    // agree for every node: the field has the target exactly when `_pointers` has one that is in the
    // checked model and of a type the META allows; otherwise (unset, null, outside, wrong type) none.
    // A pointer that holds ids keeps any target, so its field is the `_pointers` entry itself.
    function emitPointerChecks(ordered, types, rootId) {
        var groups = {};
        var keys = [];
        var chunks = [];
        var counter = 0;
        ordered.forEach(function (node) {
            inherited(types, node.metaType, 'pointers').forEach(function (pointer) {
                var owner = declaringType(types, node.metaType, 'pointers', pointer.name);
                var key = owner + '\u0000' + pointer.name;
                if (!groups[key]) {
                    groups[key] = {owner: owner, pointer: pointer, nodes: [],
                        ids: holdsIds(types, owner, pointer.targetTypes)};
                    keys.push(key);
                }
                groups[key].nodes.push(node);
            });
        });
        if (!keys.length) {
            return '';
        }
        chunks.push('def _ptrExpect (n : FCO) (p : String) (ok : _Type → Bool) : Option _NodeId :=');
        chunks.push('  match n._pointers.lookup p with');
        chunks.push('  | some i => match resolve i with');
        chunks.push('    | some t => if ok t then some i else none');
        chunks.push('    | none => none');
        chunks.push('  | none => none');
        chunks.push('');
        keys.forEach(function (key) {
            var group = groups[key];
            var owner = leanIdent(group.owner);
            var field = 'n.' + leanIdent(group.pointer.name);
            var fco = group.owner === 'FCO' ? 'n' : 'n.toFCO';
            var name = leanString(group.pointer.name);
            var targets = group.pointer.targetTypes || [];
            var claim = group.ids ? field + ' = ' + fco + '._pointers.lookup ' + name :
                '(' + field + '.map fun t => t._id) = _ptrExpect ' + fco + ' ' + name + ' (fun t => ' +
                targets.map(function (target) { return 'isA t .' + ctorIdent(target); }).join(' || ') + ')';
            var start;
            for (start = 0; start < group.nodes.length; start += FAITHFUL_BLOCK) {
                chunks.push('-- ' + group.owner + '.' + group.pointer.name);
                chunks.push('theorem ' + leanIdent('_ptr_faithful_' + counter) + ' : ∀ n ∈ (' +
                    listTerm(group.nodes.slice(start, start + FAITHFUL_BLOCK).map(function (node) {
                        var term = nodeTerm(node, rootId);
                        return node.metaType === group.owner ? term : '(' + term + ' : ' + owner + ')';
                    })) + ' : List ' + owner + '), ' + claim + ' := by decide +kernel');
                chunks.push('');
                counter += 1;
            }
        });
        return chunks.join('\n');
    }

    // `asT id`: the node with that id as a T value, if the model has one and its type is T or a
    // subtype of T. Emitted once per concept, however many collections read it.
    function emitReader(typeName, types, nodes, rootId, emitted, chunks) {
        var target = leanIdent(typeName);
        var reader = leanFix.derivedIdent('as', typeName);
        var tree = '_byId' + Object.keys(emitted).length;
        var cases = [];
        if (emitted[typeName]) {
            return reader;
        }
        emitted[typeName] = true;
        nodes.forEach(function (node) {
            var value;
            if (!isSubtype(types, node.metaType, typeName)) {
                return;
            }
            value = nodeTerm(node, rootId);
            if (node.metaType !== typeName) {
                value = '(' + value + ' : ' + target + ')';
            }
            cases.push([idKey(node), value]);
        });
        chunks.push(treeDef(tree, target, cases) + 'def ' + reader + ' (id : _NodeId) : Option ' + target + ' :=');
        chunks.push('  (' + tree + '.find id.key).filter fun e => e._id == id');
        chunks.push('');
        return reader;
    }

    function emitContained(scopeType, types, nodes, rootId, emitted) {
        var chunks = [];
        effectiveContainments(types, scopeType).forEach(function (rule) {
            var reader = emitReader(rule.childType, types, nodes, rootId, emitted, chunks);
            chunks.push('instance : _Contained ' + leanIdent(scopeType) + ' ' + leanIdent(rule.childType) + ' where');
            chunks.push('  children parent := parent._containment.filterMap ' + reader);
            chunks.push('');
        });
        return chunks.join('\n');
    }

    // Levels below the root: 0 for a model without children.
    function treeHeight(nodes, rootId) {
        var byId = {};
        var height = 0;
        var level = [rootId];
        var seen = {};
        nodes.forEach(function (node) {
            byId[node.id] = node;
        });
        while (level.length) {
            var next = [];
            level.forEach(function (id) {
                if (seen[id]) {
                    return;
                }
                seen[id] = true;
                ((byId[id] && byId[id].children) || []).forEach(function (childId) {
                    if (byId[childId]) {
                        next.push(childId);
                    }
                });
            });
            if (!next.length) {
                break;
            }
            height += 1;
            level = next;
        }
        return height;
    }

    // Lean declarations every model with descendants(...) uses: the class the constraints read and
    // two walks over containment. They go before the constraint definitions. The walks index nodes
    // by their place in the model, which is a smaller number than the id.
    var DESCENDANTS_PRELUDE = [
        '-- Every node of type `node` below a `scope` node, at any depth.',
        'class _Descendants (scope node : Type) where',
        '  descendants : scope → List node',
        '',
        '-- The nodes exactly `depth` levels below node `i`.',
        'def _layer (kids : Nat → List Nat) : Nat → Nat → List Nat',
        '  | 0, i => [i]',
        '  | depth + 1, i => (kids i).flatMap (_layer kids depth)',
        '',
        '-- Node `i` and the nodes below it, fewer than `fuel` levels down, each parent before its children.',
        'def _subtree (kids : Nat → List Nat) : Nat → Nat → List Nat',
        '  | 0, _ => []',
        '  | fuel + 1, i => i :: (kids i).flatMap (_subtree kids fuel)',
        ''
    ];

    // Only with supported(...) and descendants(T, m): nodes by number, and arrows between them, for WebGMELean.Argument.
    var SUPPORT_PRELUDE = [
        '-- The number of each node of the model, and one number that no node has.',
        'class _Numbered (scope : Type) where',
        '  number : _NodeId → Option Nat',
        '  missing : Nat',
        '',
        'def _numberOf (scope : Type) [_Numbered scope] (id : _NodeId) : Nat :=',
        '  (_Numbered.number scope id).getD (_Numbered.missing scope)',
        '',
        '-- An arrow that starts nowhere in the model supports nothing in it. One that leads nowhere keeps',
        '-- its place, so what it starts from is not taken as supported.',
        'def _arrow (scope : Type) [_Numbered scope] (source target : Option _NodeId) : Option (Nat × Nat) :=',
        '  (source.bind (_Numbered.number scope)).map fun x =>',
        '    (x, (target.bind (_Numbered.number scope)).getD (_Numbered.missing scope))',
        '',
        '-- Every node of type `node` below the node with this id, at any depth.',
        'class _Below (scope node : Type) where',
        '  below : _NodeId → List node',
        ''
    ];

    // Names of the generated declarations that check the generator itself, not the model.
    var GENERATOR_CHECKS = {
        _kids_faithful: 'The numbered child table for descendants(...) does not match the nodes\' ' +
            'children. This is a generator error, not a model error.',
        _number_faithful: 'The numbering of the nodes for supported(...) misses a node or gives two nodes the ' +
            'same number. This is a generator error, not a model error.',
        _descendants_complete: 'The walk for descendants(...) stops before the deepest node, so it ' +
            'could miss nodes. This is a generator error, not a model error.',
        _ptr_faithful: 'A pointer field of a node does not match the pointer recorded in its _pointers. ' +
            'This is a generator error, not a model error.'
    };

    var FAITHFUL_BLOCK = 64;
    var LIST_PART = 32;

    // A lookup by node number. `cases` are [number, value] pairs.
    function lookupDef(name, tree, valueType, cases, fallback) {
        return treeDef(tree, valueType, cases) +
            'def ' + name + ' (i : Nat) : ' + (fallback ? valueType : 'Option ' + valueType) + ' :=\n' +
            '  ' + (fallback ? '(' + tree + '.find i).getD ' + fallback : tree + '.find i');
    }

    // The model's side of descendants(...). Nodes are numbered in the order they are defined.
    // `_kids` lists each node's children by number, and `_kids_faithful` proves it agrees with
    // every node's `_containment`. `_descendants_complete` proves that no node sits at the depth
    // the walk stops at. Together they leave nothing about the walk to trust in the generator.
    function emitDescendants(scopeType, types, ordered, rootId, typeNames) {
        var chunks = [];
        var index = {};
        var fuel = treeHeight(ordered, rootId) + 1;
        var start;
        ordered.forEach(function (node, i) {
            index[node.id] = i;
        });
        chunks.push(lookupDef('_kids', '_kidsTree', '(List Nat)', ordered.filter(function (node) {
            return (node.children || []).some(function (childId) {
                return index[childId] !== undefined;
            });
        }).map(function (node) {
            return [index[node.id], '[' + node.children.filter(function (childId) {
                return index[childId] !== undefined;
            }).map(function (childId) {
                return index[childId];
            }).join(', ') + ']'];
        }), '[]'));
        chunks.push('');
        chunks.push(lookupDef('_fco', '_fcoTree', 'FCO', ordered.map(function (node, i) {
            return [i, nodeTerm(node, rootId) + '.toFCO'];
        }), 'checkedModel.toFCO'));
        chunks.push('');
        chunks.push('def _root : Nat := ' + index[rootId]);
        chunks.push('');
        chunks.push('def _depth : Nat := ' + fuel);
        chunks.push('');
        // In blocks: one `decide` over hundreds of nodes exceeds the elaborator's recursion depth.
        for (start = 0; start < ordered.length; start += FAITHFUL_BLOCK) {
            chunks.push('theorem ' + leanIdent('_kids_faithful_' + start) + ' : ∀ i ∈ List.range\' ' + start + ' ' +
                Math.min(FAITHFUL_BLOCK, ordered.length - start) +
                ', ((_kids i).map fun j => (_fco j)._id) = (_fco i)._containment := by decide +kernel');
            chunks.push('');
        }
        chunks.push('theorem _descendants_complete : _layer _kids _depth _root = [] := by decide +kernel');
        chunks.push('');
        typeNames.forEach(function (typeName, at) {
            var target = leanIdent(typeName);
            var reader = leanFix.derivedIdent('_nth', typeName);
            chunks.push(lookupDef(reader, '_nthTree' + at, target, ordered.filter(function (node) {
                return isSubtype(types, node.metaType, typeName);
            }).map(function (node) {
                var value = nodeTerm(node, rootId);
                if (node.metaType !== typeName) {
                    value = '(' + value + ' : ' + target + ')';
                }
                return [index[node.id], value];
            })));
            chunks.push('');
            // Only the checked model is numbered, so any other scope value has no descendants here.
            chunks.push('instance : _Descendants ' + leanIdent(scopeType) + ' ' + target + ' where');
            chunks.push('  descendants scope := if scope._id = checkedModel._id then');
            chunks.push('    ((_subtree _kids _depth _root).drop 1).filterMap ' + reader + ' else []');
            chunks.push('');
        });
        return chunks.join('\n');
    }

    // `_depth` levels reach the bottom from the root (`_descendants_complete`), so also from any
    // node below it.
    function emitBelow(scopeType, typeNames) {
        return typeNames.map(function (typeName) {
            return 'instance : _Below ' + leanIdent(scopeType) + ' ' + leanIdent(typeName) + ' where\n' +
                '  below id := match _Numbered.number ' + leanIdent(scopeType) + ' id with\n' +
                '    | some i => ((_subtree _kids _depth i).drop 1).filterMap ' +
                leanFix.derivedIdent('_nth', typeName) + '\n' +
                '    | none => []\n';
        }).join('\n');
    }

    // The model's side of supported(...). The number found for an id counts only when the node with
    // that number has that id, so two ids never share a number. `_number_faithful` proves that every
    // node is found under its own number.
    function emitNumbering(scopeType, ordered, rootId) {
        var chunks = [treeDef('_numberTree', 'Nat', ordered.map(function (node, i) {
            return [idKey(node), i];
        })) + 'def _find (id : _NodeId) : Option Nat :=\n  _numberTree.find id.key', ''];
        var start;
        chunks.push('instance : _Numbered ' + leanIdent(scopeType) + ' where');
        chunks.push('  number id := (_find id).bind fun i => if (_fco i)._id == id then some i else none');
        chunks.push('  missing := ' + ordered.length);
        chunks.push('');
        for (start = 0; start < ordered.length; start += FAITHFUL_BLOCK) {
            chunks.push('theorem ' + leanIdent('_number_faithful_' + start) + ' : ∀ i ∈ List.range\' ' + start + ' ' +
                Math.min(FAITHFUL_BLOCK, ordered.length - start) +
                ', _Numbered.number ' + leanIdent(scopeType) + ' (_fco i)._id = some i := by decide +kernel');
            chunks.push('');
        }
        return chunks.join('\n');
    }

    /**
     * What a constraint amounts to, for every model of the metamodel: theorems about `checked`, which
     * stands for any node of the scope concept. The constraint is taken apart down to parts of a known
     * shape, and each part gets the theorem that the Lean library proves for that shape:
     *
     *   exists p in P: ...          which item is left without a p when one p is removed
     *   supported(...)              nothing at or below is unsupported, and nothing runs in a circle
     *   one p in P: ...             there is such a p, and any two are the same
     *   unique(collection, attr)    two elements with the same value are the same
     *
     * `forall`, `where`, `implies`, `and` and `or` around them are followed. A part of any other shape
     * gets none. Lean checks each proof, so a mistake here cannot give a false theorem.
     */
    function generalTheorems(constraint, types, scopeType) {
        var rule = leanIdent(constraint.name);
        var known = containedInstanceBinders(types, scopeType, [constraint]);
        var params = '(checked : ' + leanIdent(scopeType) + ')' + (known ? ' ' + known : '');
        var found = [];

        // `at`: binders so far, the proof of this part from `rule`, and the innermost item.
        function walk(expr, at) {
            var domain;
            var next;
            var inner;
            if (expr.k === 'quant' && expr.q === 'forall') {
                domain = quantDomain(expr, types, scopeType, 'checked', at.env);
                next = {model: 'checked', vars: Object.create(at.env.vars)};
                next.vars[expr.variable] = {lean: leanIdent(expr.variable), typeName: domain.elementType};
                inner = at.binders.length;
                walk(expr.body, {
                    env: next,
                    binders: at.binders.concat(
                        '(' + leanIdent(expr.variable) + ' : ' + leanIdent(domain.elementType) + ')',
                        '(_h' + inner + ' : ' + leanIdent(expr.variable) + ' ∈ ' + domain.list + ')',
                        expr.condition ? '(_c' + inner + ' : ' + translateProp(expr.condition, next, types, scopeType) + ')' : []
                    ),
                    proof: at.proof + ' ' + leanIdent(expr.variable) + ' _h' + inner + (expr.condition ? ' _c' + inner : ''),
                    item: domain.elementType,
                    split: at.split
                });
            } else if (expr.k === 'bin' && expr.op === 'implies') {
                inner = at.binders.length;
                walk(expr.right, Object.assign({}, at, {
                    binders: at.binders.concat('(_c' + inner + ' : ' + translateProp(expr.left, at.env, types, scopeType) + ')'),
                    proof: at.proof + ' _c' + inner
                }));
            } else if (expr.k === 'bin' && expr.op === 'and') {
                walk(expr.left, Object.assign({}, at, {proof: '(' + at.proof + ').1', split: true}));
                walk(expr.right, Object.assign({}, at, {proof: '(' + at.proof + ').2', split: true}));
            } else if ((expr.k === 'bin' && expr.op === 'or') || (expr.k === 'quant' && expr.q === 'exists')) {
                linked(expr, at);
            } else if (expr.k === 'quant' && expr.q === 'one') {
                exactlyOne(expr, at);
            } else if (expr.k === 'runs' && expr.word === 'eventually') {
                runsMeans(expr, at);
            } else if (expr.k === 'call' && expr.name === 'supported') {
                supported(expr, at);
            } else if (expr.k === 'call' && expr.name === 'unique') {
                unique(expr, at);
            }
        }

        function add(ending, lines, meaning) {
            var name = leanFix.derivedIdent('', constraint.name, '_', ending);
            var count = found.filter(function (item) { return item.ending === ending; }).length;
            found.push({
                ending: ending,
                constraint: constraint.name,
                name: count ? leanFix.derivedIdent('', constraint.name, '_', ending + '_' + (count + 1)) : name,
                meaning: meaning,
                lines: lines
            });
        }

        // The variable of `exists` or `one`, its list, and what is said about it.
        function bound(expr, at) {
            var domain = quantDomain(expr, types, scopeType, 'checked', at.env);
            var next = {model: 'checked', vars: Object.create(at.env.vars)};
            var body;
            next.vars[expr.variable] = {lean: leanIdent(expr.variable), typeName: domain.elementType};
            body = translateProp(expr.body, next, types, scopeType);
            if (expr.condition) {
                body = '(' + translateProp(expr.condition, next, types, scopeType) + ' ∧ ' + body + ')';
            }
            return {variable: leanIdent(expr.variable), concept: domain.elementType, list: domain.list, body: body};
        }

        function linked(expr, at) {
            var options = [];
            (function split(part, reach) {
                if (part.k === 'bin' && part.op === 'or') {
                    split(part.left, reach.concat('left'));
                    split(part.right, reach.concat('right'));
                } else {
                    options.push({expr: part, reach: reach});
                }
            }(expr, []));
            options.forEach(function (option, index) {
                var p;
                var others;
                var P;
                var only;
                var left;
                if (option.expr.k !== 'quant' || option.expr.q !== 'exists') {
                    return;
                }
                p = bound(option.expr, at);
                P = '(fun ' + p.variable + ' : ' + leanIdent(p.concept) + ' => ' + p.body + ')';
                others = options.filter(function (_other, i) { return i !== index; }).map(function (other) {
                    return translateProp(other.expr, at.env, types, scopeType);
                });
                left = '(∃ ' + p.variable + ' ∈ ' + p.list + ', ' + p.variable + ' ≠ _removed ∧ ' + p.body + ')';
                only = '(' + P + ' _removed ∧ ∀ ' + p.variable + ' ∈ ' + p.list + ', ' + p.body + ' → ' +
                    p.variable + ' = _removed)';
                add('without_' + p.concept, [
                    params + ' (rule : ' + rule + ' checked)' + spaced(at.binders) + ' (_removed : ' + leanIdent(p.concept) + ') :',
                    '    (¬ ' + (others.length ? '(' + left + ' ∨ (' + others.join(' ∨ ') + '))' : left) + ') ↔',
                    '      ' + only + (others.length ? ' ∧ ¬ (' + others.join(' ∨ ') + ')' : '') + ' :=',
                    '  WebGMELean.' + (others.length
                        ? 'without_one_or (P := ' + P + ') ' + reorder(expr, at.proof, index)
                        : 'without_one (P := ' + P + ') (' + at.proof + ')') + ' _removed'
                ], 'While this rule holds, taking away one ' + p.concept + ' breaks it for ' + (at.item
                    ? 'exactly the ' + at.item + ' elements that depend on that ' + p.concept + ' alone.'
                    : 'the model exactly when nothing else satisfies it.'));
            });

            // Brings the option with this index to the front: A ∨ B ∨ C becomes B ∨ (A ∨ C).
            function reorder(tree, proof, index) {
                var leaf = 0;
                function inject(i) {
                    var rest = options.length - 1;
                    var place = i < index ? i : i - 1;
                    var term = '_o';
                    var k;
                    if (i === index) {
                        return '(Or.inl _o)';
                    }
                    if (place < rest - 1) {
                        term = '(Or.inl ' + term + ')';
                    }
                    for (k = 0; k < place; k += 1) {
                        term = '(Or.inr ' + term + ')';
                    }
                    return '(Or.inr ' + term + ')';
                }
                function cases(part, term) {
                    if (part.k === 'bin' && part.op === 'or') {
                        return '(Or.elim (' + term + ') (fun _o => ' + cases(part.left, '_o') + ') (fun _o => ' +
                            cases(part.right, '_o') + '))';
                    }
                    leaf += 1;
                    return inject(leaf - 1);
                }
                return cases(tree, proof);
            }
        }

        function exactlyOne(expr, at) {
            var p = bound(expr, at);
            var P = '(fun ' + p.variable + ' : ' + leanIdent(p.concept) + ' => ' + p.body + ')';
            add('one_' + p.concept, [
                params + ' (rule : ' + rule + ' checked)' + spaced(at.binders),
                '    (_distinct : List.Nodup ' + p.list + ') :',
                '    (∃ ' + p.variable + ' ∈ ' + p.list + ', ' + p.body + ') ∧',
                '      ∀ _p ∈ ' + p.list + ', ∀ _q ∈ ' + p.list + ', ' + P + ' _p → ' + P + ' _q → _p = _q :=',
                '  (WebGMELean.exactlyOne_iff _distinct).mp (' + at.proof + ')'
            ], 'While this rule holds, ' + (at.item ? 'every ' + at.item : 'the model') + ' has a matching ' + p.concept +
                ' and never a second one (given a list that names no ' + p.concept + ' twice).');
        }

        function supported(expr, at) {
            var parts = supportArgs(expr);
            var argument = '(' + supportName(parts) + ' checked)';
            meaning(expr, at, parts, argument);
            if (parts.where) {
                return;     // `eventually` over runs: its "evidence" is a condition on states, which nobody withdraws
            }
            // About the argument itself, not the rule, so it also holds in a model that breaks the rule.
            add('withdrawn', [
                params + ' (_gone : List Nat)',
                '    (_ends : ∀ _e ∈ _gone, ∀ _y, (_e, _y) ∉ ' + argument + '.arrows) (_x : Nat) :',
                '    (' + argument + '.Supported _x ∧ ¬ (' + argument + '.withdraw _gone).Supported _x) ↔',
                '      ' + argument + '.Supported _x ∧ ∃ _e ∈ _gone, _x = _e ∨ ' + argument + '.Reaches _x _e :=',
                '  WebGMELean.Argument.lost_iff _ends'
            ], 'If some ' + parts.evidence + ' elements are no longer accepted, the elements that lose their support are exactly the supported ' +
                'ones that rest on them (given that nothing is offered in support of those ' + parts.evidence + ' elements).');
        }

        function meaning(expr, at, parts, argument) {
            var item = '(_numberOf ' + leanIdent(scopeType) + ' (' + translateExpr(parts.item, at.env, types, scopeType) + ')._id)';
            var means = '((' + argument + '.Developed ' + item + ' ∧ ∀ _y, ' + argument + '.Reaches ' + item + ' _y → ' +
                argument + '.Developed _y) ∧\n      (¬ ' + argument + '.Reaches ' + item + ' ' + item + ' ∧ ∀ _y, ' + argument +
                '.Reaches ' + item + ' _y → ¬ ' + argument + '.Reaches _y _y))';
            var names = at.binders.map(function (binder) { return binder.slice(1).split(' : ')[0]; }).join(' ');
            var text = (at.item ? 'for every ' + at.item + ', ' : '') + 'all ' + parts.connection +
                ' chains from it lead on until they reach ' + parts.evidence + ', and none runs in a circle.';
            if (at.split) {
                add('means', [
                    params + ' (rule : ' + rule + ' checked)' + spaced(at.binders) + ' :',
                    '    ' + means + ' :=',
                    '  WebGMELean.Argument.supported_iff.mp (' + at.proof + ')'
                ], 'While this rule holds, ' + text);
                return;
            }
            // In both directions, so a rule that fails is a fact about the model too.
            add('means', [
                params + ' :',
                '    ' + rule + ' checked ↔ ' + (at.binders.length ? '∀ ' + at.binders.join(' ') + ',' : ''),
                '      ' + means + ' :=',
                names ? '  ⟨fun rule ' + names + ' => WebGMELean.Argument.supported_iff.mp (' + at.proof + '),' :
                    '  ⟨fun rule => WebGMELean.Argument.supported_iff.mp rule,',
                '    fun _all' + (names ? ' ' + names : '') + ' => WebGMELean.Argument.supported_iff.mpr (_all' +
                    (names ? ' ' + names : '') + ')⟩'
            ], 'This rule holds exactly when, ' + text);
        }

        // `eventually P`: what Runs.Eventually amounts to with the settings of the runs, for every model.
        function runsMeans(expr, at) {
            var parts = runsParts(expr, at.env, types, scopeType);
            var decl = parts.decl;
            var G = parts.graph;
            var P = parts.pred;
            var progress = progressLean(decl);
            var described;
            var lemma;
            var ending;
            if (decl.progress === 'steps') {
                described = RUNS + 'HitsIn ' + G + ' ' + P + ' ' + decl.steps + ' _s';
                lemma = RUNS + 'eventually_steps_iff ' + G;
                ending = ' within ' + decl.steps + ' steps, and none stops before.';
            } else if (decl.loops === 'kept') {
                described = RUNS + 'Hits ' + G + ' ' + progress + ' ' + P + ' _s';
                lemma = RUNS + 'eventually_iff ' + G + ' (by exact trivial)';
                ending = ', and none stops or goes round in a circle before.';
            } else if (decl.loops === 'dropped') {
                described = '¬ ' + RUNS + 'Escapes ' + G + ' ' + progress + ' ' + P + ' _s';
                lemma = RUNS + 'eventually_dropped_iff ' + G + ' (by exact trivial)';
                ending = ', and none stops before; runs that go on forever do not count.';
            } else {
                described = '¬ ' + RUNS + 'Avoids ' + G + ' ' + P + ' (fun _y => ' + RUNS + 'Graph.MayStop ' + G + ' ' + progress +
                    ' _y ∨ ' + RUNS + 'Closed ' + G + ' ' + P + ' _y) _s';
                lemma = RUNS + 'eventually_fair_iff ' + G + ' (by exact trivial)';
                ending = ', and none stops before; a run that passes a state again and again takes each step out of it in time.';
            }
            add('means', [
                params + ' :',
                '    ' + rule + ' checked ↔ ∀ _s ∈ ' + parts.starts + ', ' + described + ' := by',
                '  unfold ' + rule,
                '  exact ' + lemma
            ], 'This rule holds exactly when, for every ' + decl.start + ', every run from it reaches a ' + decl.state.of +
                ' that meets the condition' + ending + (decl.progress === 'forced' ? ' A run may stop in a state that no forced ' +
                'step leaves.' : ''));
        }

        function unique(expr, at) {
            var list = translateExpr(expr.args[0], at.env, types, scopeType);
            var attribute = expr.args[1].name || expr.args[1].v;
            add('identifies', [
                params + ' (rule : ' + rule + ' checked)' + spaced(at.binders) + ' :',
                '    ∀ _x ∈ ' + list + ', ∀ _y ∈ ' + list + ',',
                '      _x.' + leanIdent(attribute) + ' = _y.' + leanIdent(attribute) + ' → _x = _y :=',
                '  WebGMELean.same_value_same_item (' + at.proof + ')'
            ], 'While this rule holds, two ' + collectionElementType(expr.args[0], types, scopeType) + ' elements with the same ' + attribute +
                ' are one and the same.');
        }

        function spaced(binders) {
            return binders.length ? ' ' + binders.join(' ') : '';
        }

        walk(constraint.body, {env: {model: 'checked', vars: {}}, binders: [], proof: 'rule', item: null, split: false});
        return found.map(function (item) {
            return {
                constraint: item.constraint,
                name: item.name,
                meaning: item.meaning,
                // A concept may be named `a-/b`, which would end the comment.
                source: '/-- ' + item.meaning.replace(/-(?=\/)|\/(?=-)/g, '$& ') + ' -/\ntheorem ' + item.name + ' ' + item.lines.join('\n')
            };
        });
    }

    var ALWAYS_FORM = 'A rule about behavior has the form: forall x in Concept: always abs(x.quantity) <= limit.';
    // Theorems that a rule with `always` rests on: what its theory asks of the model, and whether the limit is high enough.
    var THEORY = '_theory_';
    var ENOUGH = '_enough_';

    /** The theories that a set names, with names that a theory gives to concepts replaced by the concepts themselves. */
    function applyTheories(parsed, given, types, scopeType) {
        var used = (parsed.uses || []).map(function (name) {
            var theory = given && given[name];
            if (!theory) {
                throw new Error('There is no theory "' + name + '" on this server.');
            }
            if (theory.scope && theory.scope !== scopeType) {
                throw new Error('The theory ' + name + ' is about ' + theory.scope + ', not ' + scopeType + '.');
            }
            (theory.reads || []).forEach(function (concept) {
                if (!types[concept]) {
                    throw new Error('The theory ' + name + ' needs the concept ' + concept + ', which this language does not have.');
                }
            });
            return theory;
        });
        used.forEach(function (theory) {
            Object.keys(theory.functions || {}).forEach(function (name) {
                var helper = theory.functions[name];
                if (constraintCheck.BUILT_IN[name] || helpers[name]) {
                    throw new Error('The theory ' + theory.name + ' gives rules a function ' + name + ', which ' +
                        (helpers[name] ? 'another theory of this set gives too.' : 'the language has.'));
                }
                (helper.args || []).concat(helper.descendants || []).forEach(function (kind) {
                    var concept = kind.replace(/^List /, '');
                    if (kind !== 'model' && !VALUE_TYPES[concept] && !types[concept]) {
                        throw new Error('The function ' + name + ' of the theory ' + theory.name + ' needs the concept ' + concept +
                            ', which this language does not have.');
                    }
                });
                helpers[name] = {lean: theory.name + '.' + (helper.lean || name), args: helper.args || [], returns: helper.returns || 'Prop',
                    descendants: helper.descendants || []};
            });
        });
        var names = Object.assign.apply(null, [{}].concat(used.map(function (theory) { return theory.names || {}; })));
        function known(name) {
            return !types[name] && names[name] || name;
        }
        eachExpr(parsed.constraints, function (expr) {
            if (expr.k === 'quant') {
                expr.domain = known(expr.domain);
            } else if (expr.k === 'name') {
                expr.name = known(expr.name);
            }
        });
        return used;
    }

    function isAlways(constraint) {
        var found = false;
        eachExpr([constraint], function (expr) {
            found = found || expr.k === 'always';
        });
        return found;
    }

    /**
     * A rule with `always`, as the statement about every behavior that the theory allows, and its proof: the theory's law for the
     * quantity, its conditions on the model, and a limit that is high enough. Only the last two depend on the model, and
     * Lean decides them like any other rule.
     */
    function alwaysRule(constraint, theories, types, scopeType) {
        var rule = constraint.body;
        var left = rule.k === 'quant' && rule.body.k === 'always' ? rule.body.body : null;
        var scope = leanIdent(scopeType);
        var name = leanIdent(constraint.name);
        var theory = null;
        var quantity = null;
        var x;
        var env;
        var limit;
        var binders;
        var list;
        var condition;
        var enough;
        theories = theories.filter(function (item) { return item.quantities; });
        if (!theories.length) {
            throw new Error('A rule with "always" needs a theory of how the model behaves: uses <theory>.');
        }
        if (!left || rule.q !== 'forall' || rule.below || left.k !== 'bin' || left.op !== '<=' || left.left.k !== 'call' || left.left.name !== 'abs' ||
                left.left.args.length !== 1 || left.left.args[0].k !== 'attr' || left.left.args[0].expr.k !== 'name' ||
                left.left.args[0].expr.name !== rule.variable) {
            throw new Error(ALWAYS_FORM);
        }
        theories.forEach(function (item) {
            item.quantities.forEach(function (known) {
                if (known.of === rule.domain && known.name === left.left.args[0].name) {
                    theory = item;
                    quantity = known;
                }
            });
        });
        if (!quantity) {
            throw new Error('No theory of this set says how "' + left.left.args[0].name + '" of ' + rule.domain + ' behaves. Known: ' +
                theories.map(function (item) {
                    return item.quantities.map(function (known) { return known.name + ' of ' + known.of + ' (' + known.means + ')'; }).join(', ');
                }).join(', ') + '.');
        }
        x = leanIdent(rule.variable);
        env = {model: 'checked', vars: {}};
        env.vars[rule.variable] = {lean: x, typeName: rule.domain};
        if (left.right.k === 'num') {
            // Read like the values of the model: the number 0.1 of a computer is a little more than 1/10.
            limit = '(WebGMELean.exact (' + left.right.v + ' : Float))';
        } else if (left.right.k === 'attr' && attributeType(left.right, env, types) === 'Float') {
            limit = '(WebGMELean.exact ' + x + '.' + leanIdent(left.right.name) + ')';
        } else if (left.right.k === 'attr' && attributeType(left.right, env, types) === 'Int') {
            limit = '(' + x + '.' + leanIdent(left.right.name) + ' : Rat)';
        } else {
            throw new Error('The limit after <= must be a number or a number attribute of ' + rule.variable + '.');
        }
        binders = containedInstanceBinders(types, scopeType, rule.condition ? [{body: rule.condition}] : []).match(/\[[^\]]*\]/g) || [];
        theory.reads.forEach(function (concept) {
            var binder = '[_Descendants ' + scope + ' ' + leanIdent(concept) + ']';
            if (binders.indexOf(binder) === -1) {
                binders.push(binder);
            }
        });
        function at(model) {
            list = '(_Descendants.descendants (node := ' + leanIdent(rule.domain) + ') ' + model + ')';
            condition = rule.condition ? translateProp(rule.condition, Object.assign({}, env, {model: model}), types, scopeType) + ' → ' : '';
            enough = theory.name + '.' + quantity.enough + ' ' + model + ' ' + x + ' ' + limit;
        }
        at('checked');
        constraint.definition = ['def ' + name + ' (checked : ' + scope + ') ' + binders.join(' ') + ' : Prop :=',
            '  ∀ _b : ' + theory.name + '.Behavior checked, ∀ ' + x + ' ∈ ' + list + ', ' + condition,
            '    ∀ _t, _b.flow.Within (' + theory.name + '.' + quantity.name + ' _b ' + x + ' _t) ' + limit, ''];
        at('checkedModel');
        constraint.theorems = [
            'theorem ' + leanIdent(ENOUGH + constraint.name + '_holds') + ' : ∀ ' + x + ' ∈ ' + list + ', ' + condition + enough + ' := by decide +kernel',
            '#eval IO.println (" ".intercalate (' + leanString(OFFENDING) + ' :: ' + leanString(constraint.name) + ' :: ((' + list + '.filter fun ' + x +
                ' => !decide (' + condition + enough + ')).map fun e => e._id.guid)))',
            'theorem ' + leanIdent(constraint.name + '_holds') + ' : ' + name + ' checkedModel := fun _b ' + x + ' _in' + (rule.condition ? ' _if' : '') + ' => ' +
                theory.name + '.' + quantity.law + ' _b ' + Object.keys(theory.conditions).map(function (item) {
                return leanIdent(THEORY + theory.name + '_' + item + '_holds');
            }).join(' ') + ' ' + x + ' _in _ (' + leanIdent(ENOUGH + constraint.name + '_holds') + ' ' + x + ' _in' + (rule.condition ? ' _if' : '') + ')',
            ''
        ];
        return {
            constraint: constraint.name, theory: theory.name, about: theory.about,
            needs: Object.keys(theory.conditions).map(function (item) {
                return {theorem: THEORY + theory.name + '_' + item + '_holds', text: 'It must be that ' + theory.conditions[item] + '.'};
            }).concat({theorem: ENOUGH + constraint.name + '_holds', text: quantity.otherwise.charAt(0).toUpperCase() + quantity.otherwise.slice(1) + '.', where: true})
        };
    }

    function theoryConditions(theory) {
        return Object.keys(theory.conditions || {}).map(function (item) {
            return 'theorem ' + leanIdent(THEORY + theory.name + '_' + item + '_holds') + ' : ' + theory.name + '.' + item + ' checkedModel := by decide +kernel';
        }).concat('');
    }

    var NO_RUNS = 'This language defines no runs, so always, never and eventually say nothing about its models. A theory that ' +
        'declares them is named with uses (docs/always.md).';

    /**
     * Rules with always, never or eventually, read against the runs of the language (docs/always.md):
     * - discrete runs (a theory with `runs`: a start and a step concept): `always P` becomes an ordinary rule about every state that a
     *   run reaches, `never P` is `always not P`, and `eventually P` says that every run from a start comes to a state with P;
     * - continuous runs (a theory with `quantities`): `never abs(x.q) > L` is `always abs(x.q) <= L`, and `eventually` has no law;
     * - no runs: the rule is not shown.
     * A rule that can only be not shown gets `notShown`, the reason.
     */
    function applyRuns(constraints, theories, types) {
        var discrete = theories.filter(function (theory) { return theory.runs && theory.runs.start; })[0];
        var continuous = theories.some(function (theory) { return theory.quantities; });
        return constraints.map(function (constraint) {
            var body = constraint.body;
            var inner = body.k === 'quant' && body.body.k === 'always' ? body.body : null;
            if (!isAlways(constraint)) {
                return constraint;
            }
            if (discrete && body.k === 'always') {
                return Object.assign({}, constraint, {runs: discrete.name,
                    body: {k: 'runs', word: body.word, runs: runsDecl(discrete.runs, types), body: body.body}});
            }
            if (discrete && !continuous) {
                throw new Error('With the runs of ' + discrete.name + ', a rule is always P, never P or eventually P, where P talks about ' +
                    stateOf(discrete.runs).name + ', the ' + stateOf(discrete.runs).of + ' a run is in.');
            }
            if (continuous && inner && inner.word === 'never') {
                var left = inner.body;
                if (left.k !== 'bin' || left.op !== '>') {
                    throw new Error('A rule about behavior has the form: forall x in Concept: never abs(x.quantity) > limit.');
                }
                return Object.assign({}, constraint, {body: Object.assign({}, body, {
                    body: {k: 'always', word: 'always', body: {k: 'bin', op: '<=', left: left.left, right: left.right}}})});
            }
            if (continuous && inner && inner.word === 'eventually') {
                return Object.assign({}, constraint, {body: {k: 'bool', v: true}, notShown: 'No theory of this set has a law for eventually: it says what is ' +
                    'kept at every moment, not what is reached.'});
            }
            if (continuous) {
                return constraint;
            }
            return Object.assign({}, constraint, {body: {k: 'bool', v: true}, notShown: NO_RUNS});
        });
    }

    function stateOf(runs) {
        return runs.state || {name: 'state', of: runs.stateConcept};
    }

    var RUNS = 'WebGMELean.Runs.';

    /**
     * The runs a theory declares (docs/always.md#runs), read and checked: the start, step and state concepts, the variable that
     * rules use for the state, and which runs count. `progress`: "events" (the default: a run does not stop where a step leads
     * out), "forced" (a run may stop anywhere no forced step leads out of) or {"steps": N} (at most N steps). `loops`: "kept" (the
     * default), "fair" or "dropped". `forced`: {"attribute": a, "is": v}, the steps whose attribute a reads as v.
     */
    function runsDecl(runs, types) {
        var state = stateOf(runs);
        var progress = runs.progress === undefined ? 'events' : runs.progress;
        var loops = runs.loops === undefined ? 'kept' : runs.loops;
        var forced = runs.forced || null;
        var steps = null;
        [runs.start, runs.step, state.of].forEach(function (concept) {
            if (!types[concept]) {
                throw new Error('The runs name the concept ' + concept + ', which this language does not have.');
            }
        });
        if (progress && typeof progress === 'object' && Number.isInteger(progress.steps) && progress.steps >= 0) {
            steps = progress.steps;
            progress = 'steps';
        } else if (progress !== 'events' && progress !== 'forced') {
            throw new Error('The runs say progress ' + JSON.stringify(progress) + '; progress is "events", "forced" or {"steps": N}.');
        }
        if (['kept', 'fair', 'dropped'].indexOf(loops) === -1) {
            throw new Error('The runs say loops ' + JSON.stringify(loops) + '; loops is "kept", "fair" or "dropped".');
        }
        if (progress === 'forced' && !forced) {
            throw new Error('With progress "forced", the runs say which steps are forced: "forced": {"attribute": ..., "is": ...}.');
        }
        if (forced && (typeof forced.attribute !== 'string' || ['string', 'number', 'boolean'].indexOf(typeof forced.is) === -1)) {
            throw new Error('The runs say "forced": {"attribute": name, "is": a string, number or true/false}.');
        }
        if (forced && forced.attribute !== 'name' && !inherited(types, runs.step, 'attributes').some(function (item) {
            return item.name === forced.attribute;
        })) {
            throw new Error('The runs say a step is forced by its attribute ' + forced.attribute + ', which ' + runs.step + ' does not have.');
        }
        return {start: runs.start, step: runs.step, state: state, progress: progress, steps: steps, loops: loops, forced: forced};
    }

    function progressLean(decl) {
        return decl.progress === 'steps' ? '(.steps ' + decl.steps + ')' : '.' + decl.progress;
    }

    function literalExpr(value) {
        return {k: typeof value === 'string' ? 'str' : typeof value === 'number' ? 'num' : 'bool', v: value};
    }

    function rawLiteral(value) {
        if (typeof value === 'string') {
            return '(.str ' + leanString(value) + ')';
        }
        if (typeof value === 'number') {
            return Number.isInteger(value) ? '(.int (' + value + '))' : '(.num (' + String(value) + '))';
        }
        return '(.bool ' + (value ? 'true' : 'false') + ')';
    }

    // The runs as `WebGMELean.Rules.RunsDecl`.
    function declLean(decl) {
        return '(⟨' + leanString(decl.start) + ', ' + leanString(decl.step) + ', ' + leanString(decl.state.of) + ', ' +
            (decl.forced ? '(some (' + leanString(decl.forced.attribute) + ', ' + rawLiteral(decl.forced.is) + '))' : 'none') + ', ' +
            progressLean(decl) + ', .' + decl.loops + '⟩ : ' + RULES + 'RunsDecl)';
    }

    /**
     * The parts of the generated Lean for `always`, `never` or `eventually` over discrete runs: the steps between the keys of
     * nodes (`_runEdge`: none when an end leads nowhere in the model), the forced steps, the starts, and what is asked of a key:
     * that every state with it meets the rule (always) or that some does (eventually).
     */
    function runsParts(expr, env, types, scopeType) {
        var decl = expr.runs;
        var scope = leanIdent(scopeType);
        var step = leanIdent(decl.step);
        var stepL = descendantsCollection(decl.step, env.model);
        var startL = descendantsCollection(decl.start, env.model);
        var stateL = descendantsCollection(decl.state.of, env.model);
        var v = leanIdent(decl.state.name);
        var next = {model: env.model, vars: Object.create(env.vars)};
        var cenv = {model: env.model, vars: Object.create(env.vars)};
        var bodyExpr = expr.word === 'never' ? {k: 'not', expr: expr.body} : expr.body;
        var eventually = expr.word === 'eventually';
        var body;
        var forcedTest;
        var edge = '(fun (_c : ' + step + ') => _runEdge ' + scope + ' (_c._pointers.lookup "src") (_c._pointers.lookup "dst"))';
        next.vars[decl.state.name] = {lean: v, typeName: decl.state.of};
        cenv.vars._c = {lean: '_c', typeName: decl.step};
        body = translateProp(bodyExpr, next, types, scopeType);
        forcedTest = decl.forced ? '(fun (_c : ' + step + ') => decide ' + wrapped(translateProp({k: 'bin', op: '==',
            left: {k: 'attr', expr: {k: 'name', name: '_c'}, name: decl.forced.attribute}, right: literalExpr(decl.forced.is)},
            cenv, types, scopeType)) + ')' : '(fun (_ : ' + step + ') => false)';
        var parts = {
            decl: decl, eventually: eventually, bodyExpr: bodyExpr, body: body, variable: v, edge: edge, forcedTest: forcedTest,
            stepL: stepL, startL: startL, stateL: stateL,
            graph: '(⟨(' + stepL + '.filterMap ' + edge + '), ((' + stepL + '.filter ' + forcedTest + ').filterMap ' + edge + ')⟩ : ' +
                RUNS + 'Graph)',
            starts: '(' + startL + '.map fun _x => _x._id.key)',
            settings: progressLean(decl) + ' .' + decl.loops,
            predBody: eventually ? '∃ ' + v + ' ∈ ' + stateL + ', ' + v + '._id.key = _k ∧ ' + body :
                '∀ ' + v + ' ∈ ' + stateL + ', ' + v + '._id.key = _k → ' + body
        };
        parts.pred = '(fun _k => ' + parts.predBody + ')';
        return parts;
    }

    function runsProp(expr, env, types, scopeType) {
        var parts = runsParts(expr, env, types, scopeType);
        return '(' + RUNS + (parts.eventually ? 'Eventually ' : 'Always ') + parts.graph + ' ' + parts.starts + ' ' + parts.settings + ' ' +
            parts.pred + ')';
    }

    // Constraints with always, never or eventually over discrete runs.
    function runsUsed(constraints) {
        var found = false;
        eachExpr(constraints, function (expr) {
            found = found || expr.k === 'runs';
        });
        return found;
    }

    // Only with discrete runs: a step between the keys of two nodes of the model, or none if an end lies outside it.
    var RUNS_PRELUDE = [
        'def _runEdge (scope : Type) [_Numbered scope] (source target : Option _NodeId) : Option (Nat × Nat) :=',
        '  match source, target with',
        '  | some s, some t => if (_Numbered.number scope s).isSome && (_Numbered.number scope t).isSome then some (s.key, t.key) else none',
        '  | _, _ => none',
        ''
    ];

    /*
     * With loops dropped, runs that go on forever do not count. From a start where every run goes on forever no run is left, and
     * the rule would hold for no reason. It rests on a theorem that some run from every start ends; the rule is not shown without it.
     */
    function runsLeftRule(constraint, types, scopeType) {
        var parts = runsParts(constraint.body, {model: 'checkedModel', vars: {}}, types, scopeType);
        var need = THEORY + 'runs_' + constraint.name + '_holds';
        return {
            record: {constraint: constraint.name, theory: constraint.runs, about: '', needs: [{theorem: need,
                text: 'With loops dropped, runs that go on forever do not count, and from some ' + parts.decl.start +
                    ' every run goes on forever: no runs are left there, so the rule says nothing.'}]},
            theorems: ['theorem ' + leanIdent(need) + ' : ' + RUNS + 'runsLeft ' + parts.graph + ' ' + parts.starts + ' ' +
                progressLean(parts.decl) + ' = true := by decide +kernel', '']
        };
    }

    // A rule that can only be not shown: one theorem that fails, with the reason, and the rule resting on it.
    function notShownRule(constraint) {
        var need = THEORY + 'none_' + constraint.name + '_holds';
        return {
            record: {constraint: constraint.name, theory: '', about: '', needs: [{theorem: need, text: constraint.notShown}]},
            theorems: ['theorem ' + leanIdent(need) + ' : False := by decide',
                'theorem ' + leanIdent(constraint.name + '_holds') + ' : False := ' + leanIdent(need), '']
        };
    }

    // Only with reachableStd and reachableBy: an arrow between two nodes of the model, or none if an end lies outside it.
    var REACH_PRELUDE = [
        'def _edge (scope : Type) [_Numbered scope] (source target : Option _NodeId) : Option (Nat × Nat) :=',
        '  (source.bind (_Numbered.number scope)).bind fun x => (target.bind (_Numbered.number scope)).map fun y => (x, y)',
        ''
    ];

    /*
     * The translation check (research/translation-check/plan.md, Task 2). Each rule is written a second time,
     * as data (`X_rule : WebGMELean.Rules.Rule`), by ruleData, which reads only the parsed rule. Then
     * `X_agrees` says that the generated proposition `X` holds exactly when `X_rule` holds in the sense of
     * `WebGMELean.Rules.Holds`, for every model that agrees with the generated one in the facts of
     * `X_faithful`. agreeProof writes its proof in the shape of the generated proposition, from the lemmas of
     * lean/WebGMELean/RulesAgree.lean; Lean checks it, so a mistake there makes the proof fail, not a wrong claim.
     * A form that is not covered yet leaves the rule's translation unchecked, with the reason.
     */
    var RULES = 'WebGMELean.Rules.';

    function notCovered(what) {
        var err = new Error(what);
        err.notCovered = true;
        throw err;
    }

    // ---- The rule as data. Reads only the parsed rule: no types, no generated Lean. ----

    function ruleVar(vars, name) {
        var index = vars.indexOf(name);
        if (index === -1) {
            notCovered('the name ' + name + ' is not a variable of the rule');
        }
        return '(.var ' + index + ')';
    }

    function ruleTerm(expr, vars) {
        if (expr.k === 'name') {
            return ruleVar(vars, expr.name);
        }
        if (expr.k === 'str') {
            return '(.lit (.str ' + leanString(expr.v) + '))';
        }
        if (expr.k === 'num') {
            if (Number.isInteger(expr.v)) {
                return '(.lit (.int ' + (expr.v < 0 ? '(' + expr.v + ')' : String(expr.v)) + '))';
            }
            return '(.lit (.num ' + String(expr.v) + '))';
        }
        if (expr.k === 'bool') {
            return '(.lit (.bool ' + (expr.v ? 'true' : 'false') + '))';
        }
        if (expr.k === 'attr' && ['parent', 'children', 'siblings'].indexOf(expr.name) === -1) {
            return '(.attr ' + ruleTerm(expr.expr, vars) + ' ' + leanString(expr.name) + ')';
        }
        if (expr.k === 'ptr') {
            return '(.ptr ' + ruleTerm(expr.expr, vars) + ' ' + leanString(expr.name) + ')';
        }
        if (expr.k === 'attr' && expr.name === 'parent') {
            return '(.parent ' + ruleTerm(expr.expr, vars) + ')';
        }
        if (expr.k === 'call' && (expr.name === 'isInt' || expr.name === 'stringToInt') && expr.args.length === 1) {
            return '(.' + (expr.name === 'isInt' ? 'isInt' : 'toInt') + ' ' + ruleTerm(expr.args[0], vars) + ')';
        }
        return notCovered(describeForm(expr));
    }

    // `x.children` or `x.siblings` as a collection.
    function isKin(expr) {
        return !!expr && expr.k === 'attr' && (expr.name === 'children' || expr.name === 'siblings');
    }

    function ruleKin(expr, vars) {
        return '(.' + (expr.name === 'children' ? 'kids' : 'siblings') + ' ' + ruleTerm(expr.expr, vars) + ')';
    }

    function isCsv(expr) {
        return !!expr && expr.k === 'call' && expr.name === 'csvToStrings' && expr.args.length === 1;
    }

    // `T` (the scope's T children) or `descendants(T[, x])`.
    function ruleColl(within, concept, below, vars) {
        var scope = '(.var ' + vars.length + ')';
        if (within === 'children') {
            return '(.children ' + leanString(concept) + ' ' + scope + ')';
        }
        if (within === 'descendants') {
            return '(.descendants ' + leanString(concept) + ' ' + (below ? ruleVar(vars, below) : scope) + ')';
        }
        return notCovered('a quantifier over a collection other than T, descendants(T), x.children, x.siblings or csvToStrings(...)');
    }

    function ruleCollArg(arg, vars) {
        if (arg && arg.k === 'name') {
            return ruleColl('children', arg.name, null, vars);
        }
        if (arg && arg.k === 'call' && arg.name === 'descendants') {
            return ruleColl('descendants', descendantsArg(arg), descendantsBelow(arg), vars);
        }
        return notCovered('a collection other than T or descendants(T)');
    }

    function ruleData(expr, vars) {
        var inner;
        var value;
        var parts;
        if (expr.k === 'runs') {
            // The state is variable 0 of the body; `never P` is `always (not P)`.
            inner = ruleData(expr.word === 'never' ? {k: 'not', expr: expr.body} : expr.body, [expr.runs.state.name].concat(vars));
            return '(.' + (expr.word === 'eventually' ? 'eventually' : 'always') + ' ' + declLean(expr.runs) + ' (.var ' + vars.length +
                ') ' + inner + ')';
        }
        if (expr.k === 'bool') {
            return '(.lit ' + (expr.v ? 'true' : 'false') + ')';
        }
        if (expr.k === 'not') {
            return '(.not ' + ruleData(expr.expr, vars) + ')';
        }
        if (expr.k === 'quant') {
            if (expr.q !== 'forall' && expr.q !== 'exists' && expr.q !== 'one') {
                notCovered('`' + expr.q + '`');
            }
            inner = [expr.variable].concat(vars);
            if (expr.within === 'collection' && isCsv(expr.collection) && expr.q !== 'one' && !expr.condition) {
                return '(' + (expr.q === 'forall' ? '.allText' : '.anyText') + ' (.csv ' + ruleTerm(expr.collection.args[0], vars) + ') ' +
                    ruleData(expr.body, inner) + ')';
            }
            if (expr.within === 'collection' && isKin(expr.collection) && expr.q !== 'one' && !expr.condition) {
                return '(' + (expr.q === 'forall' ? '.all ' : '.any ') + ruleKin(expr.collection, vars) + ' (.lit true) ' +
                    ruleData(expr.body, inner) + ')';
            }
            return '(' + {forall: '.all ', exists: '.any ', one: '.one '}[expr.q] + ruleColl(expr.within, expr.domain, expr.below, vars) +
                ' ' + (expr.condition ? ruleData(expr.condition, inner) : '(.lit true)') + ' ' + ruleData(expr.body, inner) + ')';
        }
        if (expr.k === 'bin' && (expr.op === 'and' || expr.op === 'or' || expr.op === 'implies')) {
            return '(' + {and: '.and ', or: '.or ', implies: '.implies '}[expr.op] + ruleData(expr.left, vars) + ' ' +
                ruleData(expr.right, vars) + ')';
        }
        if (expr.k === 'bin' && (expr.op === '==' || expr.op === '!=')) {
            if (expr.left.k === 'null' || expr.right.k === 'null') {
                value = expr.left.k === 'null' ? expr.right : expr.left;
                // `x->p == null`: the pointer has no target. Through another pointer, the value is missing.
                inner = value.k === 'ptr' && !optionValued(value.expr) ?
                    '(.noTarget ' + ruleTerm(value.expr, vars) + ' ' + leanString(value.name) + ')' :
                    '(.eq ' + ruleTerm(value, vars) + ' (.lit .null))';
            } else {
                inner = '(.eq ' + ruleTerm(expr.left, vars) + ' ' + ruleTerm(expr.right, vars) + ')';
            }
            return expr.op === '==' ? inner : '(.not ' + inner + ')';
        }
        if (expr.k === 'bin' && (expr.op === '<' || expr.op === '<=' || expr.op === '>' || expr.op === '>=')) {
            // `s > t` is `t < s`.
            return '(' + (expr.op === '<' || expr.op === '>' ? '.lt ' : '.le ') +
                (expr.op === '<' || expr.op === '<=' ? ruleTerm(expr.left, vars) + ' ' + ruleTerm(expr.right, vars) :
                    ruleTerm(expr.right, vars) + ' ' + ruleTerm(expr.left, vars)) + ')';
        }
        if (expr.k === 'bin' && expr.op === 'in' && isKin(expr.right)) {
            return '(.inColl ' + ruleTerm(expr.left, vars) + ' ' + ruleKin(expr.right, vars) + ')';
        }
        if (expr.k === 'bin' && expr.op === 'in') {
            if (expr.right.k !== 'set' || !expr.right.index || expr.right.index.k !== 'str') {
                notCovered('`in` with something other than a set');
            }
            return '(.inSet ' + ruleTerm(expr.left, vars) + ' ' + ruleTerm(expr.right.expr, vars) + ' ' +
                leanString(expr.right.index.v) + ')';
        }
        if (expr.k === 'call' && expr.name === 'isInt' && expr.args.length === 1) {
            return '(.eq ' + ruleTerm(expr, vars) + ' (.lit (.bool true)))';
        }
        if (expr.k === 'call' && expr.name === 'isSet' && expr.args.length === 1 && expr.args[0].k === 'ptr') {
            return '(.isSet ' + ruleTerm(expr.args[0].expr, vars) + ' ' + leanString(expr.args[0].name) + ')';
        }
        if (expr.k === 'call' && expr.name === 'unique' && expr.args.length === 2) {
            value = expr.args[1].k === 'name' ? expr.args[1].name : expr.args[1].v;
            return '(.unique ' + ruleCollArg(expr.args[0], vars) + ' ' + leanString(value) + ')';
        }
        if (expr.k === 'call' && expr.name === 'supported') {
            parts = supportArgs(expr);
            return '(.supported ' + ruleTerm(parts.item, vars) + ' (.var ' + vars.length + ') ' + leanString(parts.connection) +
                ' ' + leanString(parts.evidence) + ' ' + (parts.reference ? '(some (' + leanString(parts.reference) + ', ' +
                leanString(parts.pointer) + '))' : 'none') + ')';
        }
        if (expr.k === 'attr' && ['parent', 'children', 'siblings'].indexOf(expr.name) === -1) {
            // A Boolean attribute on its own.
            return '(.eq ' + ruleTerm(expr, vars) + ' (.lit (.bool true)))';
        }
        return notCovered(describeForm(expr));
    }

    function describeForm(expr) {
        if (expr.k === 'call') {
            return '`' + expr.name + '(...)`';
        }
        if (expr.k === 'bin') {
            return '`' + expr.op + '`';
        }
        if (expr.k === 'attr') {
            return '`.' + expr.name + '`';
        }
        if (expr.k === 'set') {
            return 'sets';
        }
        return 'this form (' + expr.k + ')';
    }

    // ---- The proof, in the shape of the generated proposition ----

    // How a typed value is read as a `Val`, and the laws that relate its `=` and `==` to `Val.same`.
    function encoding(kind) {
        var node;
        if (kind === 'String' || kind === 'Int' || kind === 'Bool') {
            var short = {String: 'str', Int: 'int', Bool: 'bool'}[kind];
            return {kind: kind, enc: RULES + 'Val.' + short, eqLaw: RULES + 'eq_' + short, beqLaw: RULES + 'beq_' + short};
        }
        if (kind === 'Float') {
            return {kind: kind, enc: RULES + 'Val.num', eqLaw: null, beqLaw: RULES + 'beq_num'};
        }
        if (kind.indexOf('node:') === 0) {
            node = kind.slice(5);
            return {kind: kind, node: node, enc: '(fun _x : ' + node + ' => ' + RULES + 'Val.node _x._id.key)',
                beqLaw: '(' + RULES + 'beq_node (fun _x : ' + node + ' => _x._id.key) (fun _a _b => _beq_key _a._id _b._id))'};
        }
        if (kind.indexOf('opt:') === 0) {
            node = kind.slice(4);
            return {kind: kind, node: node, optional: true,
                enc: '(fun _o : Option ' + node + ' => ' + RULES + 'Val.opt (_o.map fun _x => ' + RULES + 'Val.node _x._id.key))',
                beqLaw: '(' + RULES + 'beq_opt _ ' + encoding('node:' + node).beqLaw + ' (fun _ => rfl) (fun _ => rfl))'};
        }
        if (kind === 'ids') {
            return {kind: kind, optional: true, ids: true,
                enc: '(fun _o : Option _NodeId => ' + RULES + 'Val.opt (_o.map fun _i => ' + RULES + 'Val.node _i.key))',
                beqLaw: '(' + RULES + 'beq_opt (fun _i : _NodeId => ' + RULES + 'Val.node _i.key) (fun _a _b => _beq_key _a _b) ' +
                    '(fun _ => rfl) (fun _ => rfl))'};
        }
        return notCovered('values of type ' + kind);
    }

    function agreeContext(types, scopeType) {
        return {types: types, scopeType: scopeType, env: {model: 'checked', vars: {}}, binders: [], facts: [], factKeys: {},
            checks: [], hyps: 0, inv: false};
    }

    function envList(ctx) {
        return '[' + ctx.binders.map(function (binder) { return binder.lean + '._id.key'; }).concat('checked._id.key').join(', ') + ']';
    }

    // How Task 3 proves a fact for one model: the kernel decides `check` for every element of the binders, and
    // `lemma` turns that into the fact. Without a check, the fact itself is decided.
    function valueFact(left, right) {
        return {statement: left + ' = ' + right, lemma: RULES + 'Val.ident_sound',
            check: RULES + 'Val.ident (' + left + ') (' + right + ')'};
    }

    function sameFact(raw, typed) {
        return {statement: RULES + 'SameNodes (' + raw + ') (' + typed + ') = true', lemma: RULES + 'same_of_check',
            check: RULES + 'sameCheck (' + raw + ') (' + typed + ')'};
    }

    function nodupFact(list) {
        return {statement: '(' + list + ').Nodup', lemma: RULES + 'nodup_of_check', check: RULES + 'nodupCheck (' + list + ')'};
    }

    // A fact for X_faithful, for every element of the binders it names (outermost first). Returns how the
    // proof refers to it.
    function agreeFact(ctx, over, fact) {
        var statement = typeof fact === 'string' ? fact : fact.statement;
        var text = over.map(function (binder) {
            return '∀ ' + binder.lean + ' ∈ ' + binder.list + ', ';
        }).join('') + statement;
        var name = ctx.factKeys[text];
        if (!name) {
            name = '_f' + ctx.facts.length;
            ctx.factKeys[text] = name;
            ctx.facts.push('  ' + name + ' : ' + text);
            ctx.checks.push({over: over.map(function (binder) { return {lean: binder.lean, list: binder.list, hyp: binder.hyp}; }),
                lemma: typeof fact === 'string' ? null : fact.lemma, check: typeof fact === 'string' ? null : fact.check});
        }
        return '(_rf.' + name + over.map(function (binder) { return ' ' + binder.lean + ' ' + binder.hyp; }).join('') + ')';
    }

    function binderOf(ctx, expr) {
        var bound = expr && expr.k === 'name' ? boundVar(ctx.env, expr.name) : null;
        var found = null;
        if (!bound) {
            return null;
        }
        ctx.binders.forEach(function (binder) {
            if (!found && binder.name === expr.name) {
                found = binder;
            }
        });
        return found;
    }

    function attributeKind(typeName, name, types) {
        var found = name === 'name' ? 'String' : null;
        inherited(types, typeName, 'attributes').forEach(function (attribute) {
            if (attribute.name === name) {
                found = attribute.leanType || 'String';
            }
        });
        return found;
    }

    function pointerKind(typeName, name, types) {
        var targets = null;
        inherited(types, typeName, 'pointers').forEach(function (pointer) {
            if (pointer.name === name) {
                targets = pointer.targetTypes || [];
            }
        });
        if (!targets) {
            return notCovered('a pointer the concept does not have');
        }
        if (holdsIds(types, declaringType(types, typeName, 'pointers', name), targets)) {
            return 'ids';
        }
        // Several concepts: the generated field holds a sum of them (`_A_B_Ref`), compared by ids as an element is.
        return 'opt:' + (targets.length === 1 ? leanIdent(targets[0]) : leanFix.derivedIdent.apply(null, ['_'].concat(targets, 'Ref')));
    }

    // A term: a proof of `evalT ... = enc value`, and the encoding.
    function agreeTerm(expr, ctx) {
        var binder;
        var kind;
        if (expr.k === 'name') {
            binder = binderOf(ctx, expr);
            if (!binder) {
                return notCovered('the name ' + expr.name);
            }
            return {proof: '(' + RULES + 'ev_var rfl)', enc: encoding(binder.value ? binder.typeName : 'node:' + binder.typeName)};
        }
        if (expr.k === 'str') {
            return {proof: RULES + 'ev_lit', enc: encoding('String'), literal: true};
        }
        if (expr.k === 'bool') {
            return {proof: RULES + 'ev_lit', enc: encoding('Bool'), literal: true};
        }
        if (expr.k === 'num') {
            if (!Number.isInteger(expr.v)) {
                return {proof: RULES + 'ev_lit', enc: encoding('Float'), literal: true};
            }
            return {proof: RULES + 'ev_lit', enc: encoding('Int'), literal: true, integer: true};
        }
        if (expr.k === 'call' && (expr.name === 'isInt' || expr.name === 'stringToInt') && expr.args.length === 1) {
            var text = agreeTerm(expr.args[0], ctx);
            if (text.enc.kind !== 'String') {
                return notCovered(expr.name + ' of something other than a text');
            }
            return {proof: '(' + RULES + (expr.name === 'isInt' ? 'ev_isInt ' : 'ev_toInt ') + text.proof + ')',
                enc: encoding(expr.name === 'isInt' ? 'Bool' : 'Int')};
        }
        binder = expr.expr && binderOf(ctx, expr.expr);
        if (binder && binder.value) {
            return notCovered('a value read from a text');
        }
        if (expr.k === 'attr' && binder && expr.name === 'parent') {
            var parentEnc = encoding('ids');
            return {proof: '(' + RULES + 'ev_parent (' + RULES + 'ev_var rfl) ' + agreeFact(ctx, binder.over,
                valueFact(RULES + 'parentVal _rm ' + binder.lean + '._id.key', parentEnc.enc + ' (parentOf ' +
                fcoView(expr.expr, ctx.env, ctx.types, ctx.scopeType) + ')')) + ')', enc: parentEnc};
        }
        if (expr.k === 'attr' && binder && ['parent', 'children', 'siblings'].indexOf(expr.name) === -1) {
            kind = attributeKind(binder.typeName, expr.name, ctx.types);
            if (!kind) {
                return notCovered('an attribute the concept does not have');
            }
            var enc = encoding(kind);
            return {proof: '(' + RULES + 'ev_attr (' + RULES + 'ev_var rfl) ' + agreeFact(ctx, binder.over,
                valueFact(RULES + 'attrOf _rM _rm ' + binder.lean + '._id.key ' + leanString(expr.name), enc.enc + ' ' +
                binder.lean + '.' + leanIdent(expr.name))) + ')', enc: enc};
        }
        if (expr.k === 'ptr' && binder) {
            kind = pointerKind(binder.typeName, expr.name, ctx.types);
            var penc = encoding(kind);
            return {proof: '(' + RULES + 'ev_ptr (' + RULES + 'ev_var rfl) ' + agreeFact(ctx, binder.over,
                valueFact(RULES + 'target _rM _rm ' + binder.lean + '._id.key ' + leanString(expr.name), RULES + 'Val.opt (' +
                binder.lean + '.' + leanIdent(expr.name) + '.map fun _y => .node ' + (kind === 'ids' ? '_y.key' : '_y._id.key') +
                ')')) + ')', enc: penc};
        }
        return notCovered(expr.k === 'attr' || expr.k === 'ptr' ? 'reading through a pointer' : describeForm(expr));
    }

    // The concept two node encodings are compared at: the one the other specializes.
    function commonNode(a, b, types) {
        if (a === b) {
            return a;
        }
        if (typeChain(types, a).map(leanIdent).indexOf(b) !== -1) {
            return b;
        }
        if (typeChain(types, b).map(leanIdent).indexOf(a) !== -1) {
            return a;
        }
        return notCovered('elements of unrelated concepts compared');
    }

    // The encoding both sides of `==` are read with.
    function comparedEncoding(left, right, ctx) {
        var l = left.enc;
        var r = right.enc;
        if (l.node && r.node) {
            var node = commonNode(l.node, r.node, ctx.types);
            return encoding((l.optional || r.optional ? 'opt:' : 'node:') + node);
        }
        if (l.ids && r.ids) {
            return l;
        }
        if (l.ids || r.ids) {
            return notCovered('a pointer that holds ids, compared with ==');
        }
        if (l.kind !== r.kind) {
            if ((l.kind === 'Float' && right.integer) || (r.kind === 'Float' && left.integer)) {
                return notCovered('a decimal number compared with an integer');
            }
            return notCovered('values of different types compared');
        }
        return l;
    }

    function agreeQuant(expr, ctx, prop) {
        var domain = quantDomain(expr, ctx.types, ctx.scopeType, ctx.env.model, ctx.env);
        var leanVar = leanIdent(expr.variable);
        var below;
        var coll;
        var binder;
        var saved = {env: ctx.env, binders: ctx.binders};
        var key = '(fun _x : ' + leanIdent(domain.elementType) + ' => _x._id.key)';
        var cond = null;
        var body;
        if (!prop) {
            notCovered('a quantifier inside a value');
        }
        if (expr.q !== 'forall' && expr.q !== 'exists' && expr.q !== 'one') {
            notCovered('`' + expr.q + '`');
        }
        if (expr.within === 'collection' && isCsv(expr.collection) && expr.q !== 'one') {
            return agreeTextQuant(expr, ctx);
        }
        if (expr.within === 'collection' && isKin(expr.collection) && expr.q !== 'one') {
            below = binderOf(ctx, expr.collection.expr);
            if (!below || below.value) {
                notCovered('children or siblings of something other than an element variable');
            }
            coll = '(' + RULES + (expr.collection.name === 'children' ? 'same_kids' : 'same_siblings') + ' rfl ' +
                agreeFact(ctx, below.over, sameFact(RULES + (expr.collection.name === 'children' ? 'kidsOf' : 'siblingsOf') +
                ' _rm ' + below.lean + '._id.key', '(' + domain.list + ').map ' + key)) + ')';
        } else if (expr.within === 'children') {
            coll = '(' + RULES + 'same_children rfl ' + agreeFact(ctx, [], sameFact(RULES + 'childrenOf _rm ' +
                leanString(expr.domain) + ' checked._id.key', '(' + domain.list + ').map ' + key)) + ')';
        } else if (expr.within === 'descendants') {
            below = expr.below ? binderOf(ctx, {k: 'name', name: expr.below}) : null;
            if (expr.below && !below) {
                notCovered('descendants below a name that is not a variable');
            }
            coll = '(' + RULES + 'same_descendants rfl ' + agreeFact(ctx, below ? below.over : [], sameFact(RULES +
                'descendantsOf _rm _rd ' + leanString(expr.domain) + ' ' + (below ? below.lean : 'checked') +
                '._id.key', '(' + domain.list + ').map ' + key)) + ')';
        } else {
            notCovered('a quantifier over a collection other than T or descendants(T)');
        }
        binder = {name: expr.variable, lean: leanVar, typeName: leanIdent(domain.elementType), list: domain.list,
            hyp: '_rh' + (ctx.hyps++)};
        binder.over = (below ? below.over : []).concat([binder]);
        ctx.env = {model: ctx.env.model, vars: Object.create(ctx.env.vars)};
        ctx.env.vars[expr.variable] = {lean: leanVar, typeName: domain.elementType};
        ctx.binders = [binder].concat(ctx.binders);
        if (expr.condition) {
            cond = agreeProp(expr.condition, ctx);
        }
        body = agreeProp(expr.body, ctx);
        ctx.env = saved.env;
        ctx.binders = saved.binders;
        if (expr.q === 'one') {
            // `ExactlyOne L fun x => (w ∧ b)`: the list must hold each node once.
            return '(' + RULES + 'ag_one ' + key + ' ' + coll + ' ' + agreeFact(ctx, below ? below.over : [],
                nodupFact('(' + domain.list + ').map ' + key)) + ' (fun ' + leanVar + ' ' + binder.hyp + ' => ' +
                (cond ? 'and_congr ' + cond + ' ' + body : RULES + 'one_body ' + body) + '))';
        }
        return '(' + RULES + 'ag_' + (expr.q === 'forall' ? 'all' : 'any') + (cond ? '_where' : '') + ' ' + key + ' ' + coll +
            (cond ? ' (fun ' + leanVar + ' ' + binder.hyp + ' => ' + cond + ')' : '') +
            ' (fun ' + leanVar + ' ' + binder.hyp + ' => ' + body + '))';
    }

    /*
     * `all(x in csvToStrings(t), b)` or `any(...)`: x is a text. The generated Lean ranges over the list that
     * `WebGMELean.Text.csvToStrings` gives, as the rule's meaning does, so no fact about the model is needed beyond t's value.
     */
    function agreeTextQuant(expr, ctx) {
        var text = agreeTerm(expr.collection.args[0], ctx);
        var leanVar = leanIdent(expr.variable);
        var saved = {env: ctx.env, binders: ctx.binders};
        var binder;
        var body;
        if (text.enc.kind !== 'String') {
            notCovered('csvToStrings of something other than a text');
        }
        binder = {name: expr.variable, lean: leanVar, typeName: 'String', value: true, list: null, hyp: '_rh' + (ctx.hyps++)};
        binder.over = null;
        ctx.env = {model: ctx.env.model, vars: Object.create(ctx.env.vars)};
        ctx.env.vars[expr.variable] = {lean: leanVar, typeName: 'String'};
        ctx.binders = [binder].concat(ctx.binders);
        body = agreeProp(expr.body, ctx);
        ctx.env = saved.env;
        ctx.binders = saved.binders;
        return '(' + RULES + (expr.q === 'forall' ? 'ag_allText ' : 'ag_anyText ') + text.proof + ' (fun ' + leanVar + ' ' +
            binder.hyp + ' => ' + body + '))';
    }

    // A comparison stated with ids (byIds): a pointer, or a parent, and an element.
    function agreeIds(expr, ctx) {
        var ptrFirst = expr.left.k === 'ptr' || (expr.left.k === 'attr' && expr.left.name === 'parent');
        var ptr = ptrFirst ? expr.left : expr.right;
        var node = ptrFirst ? expr.right : expr.left;
        var owner = ptr.k === 'ptr' || (ptr.k === 'attr' && ptr.name === 'parent') ? binderOf(ctx, ptr.expr) : null;
        if (expr.op === 'in') {
            return agreeIn(expr, ctx, true);
        }
        if (!owner || !binderOf(ctx, node)) {
            return notCovered('parents, children or siblings compared');
        }
        var p = agreeTerm(ptr, ctx);
        var n = agreeTerm(node, ctx);
        var name = 'ag_' + (expr.op === '==' ? 'eq' : 'ne') + (p.enc.ids ? '_idv' : '_ids') + (expr.left === ptr ? '' : '\'');
        return '(' + RULES + name + ' _NodeId.key _key_inj ' + (p.enc.ids ? '' : '(fun _e : ' + p.enc.node + ' => _e._id) ') +
            p.proof + ' ' + n.proof + ')';
    }

    /*
     * `x in y[S]`, as translateExpr or translateProp writes it: by ids (`x._id ∈ ids`, or `ids.contains x._id`) when byIds
     * applies, else `(y.S).contains x`. The fact: the list asked holds the same nodes as the members of the set.
     */
    function agreeIn(expr, ctx, prop) {
        var set = expr.right;
        if (isKin(set)) {
            return agreeInKin(expr, ctx, prop);
        }
        var owner = set.k === 'set' && set.index && set.index.k === 'str' ? binderOf(ctx, set.expr) : null;
        var item = binderOf(ctx, expr.left);
        var ids = byIds(expr, ctx.env, ctx.types, ctx.scopeType);
        var list;
        var key;
        var law;
        if (!owner || !item) {
            return notCovered(set.k === 'set' ? '`in` a set of something other than a variable' : '`in` with something other than a set');
        }
        if (ids) {
            list = ids.right;
            key = '_NodeId.key';
            law = prop ? '_key_inj' : '_beq_key';
        } else {
            list = '(' + translateExpr(set, ctx.env, ctx.types, ctx.scopeType) + ')';
            key = '(fun _e : ' + item.typeName + ' => _e._id.key)';
            law = '(fun _a _b => _beq_key _a._id _b._id)';
            if (prop) {
                return notCovered('`in` stated as a proposition');
            }
        }
        return '(' + RULES + (prop ? 'ag_mem ' : 'ag_memb ') + key + ' ' + law + ' (' + RULES + 'ev_var rfl) (' + RULES +
            'ev_var rfl) ' + agreeFact(ctx, owner.over, sameFact(RULES + 'members _rm ' + owner.lean + '._id.key ' +
            leanString(set.index.v), list + '.map ' + key)) + ')';
    }

    // `x in y.children` or `x in y.siblings`, as byIds writes it: the ids of y's children, or of its siblings.
    function agreeInKin(expr, ctx, prop) {
        var owner = binderOf(ctx, expr.right.expr);
        var item = binderOf(ctx, expr.left);
        var ids = byIds(expr, ctx.env, ctx.types, ctx.scopeType);
        var children = expr.right.name === 'children';
        if (!owner || !item || owner.value || item.value || !ids) {
            return notCovered('`in` children or siblings of something other than an element variable');
        }
        return '(' + RULES + (prop ? 'ag_memColl _NodeId.key _key_inj ' : 'ag_memCollb _NodeId.key _beq_key ') + '(' + RULES +
            'ev_var rfl) (' + RULES + (children ? 'same_kids' : 'same_siblings') + ' rfl ' + agreeFact(ctx, owner.over,
            sameFact(RULES + (children ? 'kidsOf' : 'siblingsOf') + ' _rm ' + owner.lean + '._id.key', '(' + ids.right +
            ').map _NodeId.key')) + '))';
    }

    function agreeUnique(expr, ctx) {
        var arg = expr.args[0];
        var attrName = expr.args[1].name || expr.args[1].v;
        var elementType = collectionElementType(arg, ctx.types, ctx.scopeType);
        var list = wrapped(translateExpr(arg, ctx.env, ctx.types, ctx.scopeType));
        var key = '(fun _x : ' + leanIdent(elementType) + ' => _x._id.key)';
        var enc = encoding(attributeKind(elementType, attrName, ctx.types));
        var coll;
        var item = {lean: '_x', list: list, hyp: '_rhx'};
        if (arg.k === 'name') {
            coll = '(' + RULES + 'same_children rfl ' + agreeFact(ctx, [], sameFact(RULES + 'childrenOf _rm ' +
                leanString(arg.name) + ' checked._id.key', list + '.map ' + key)) + ')';
        } else if (descendantsBelow(arg)) {
            return notCovered('unique over descendants(T, x)');
        } else {
            coll = '(' + RULES + 'same_descendants rfl ' + agreeFact(ctx, [], sameFact(RULES +
                'descendantsOf _rm _rd ' + leanString(descendantsArg(arg)) + ' checked._id.key', list + '.map ' + key)) + ')';
        }
        return '(' + RULES + 'ag_unique ' + key + ' (fun _e : ' + leanIdent(elementType) + ' => _e.' + leanIdent(attrName) + ') ' +
            enc.enc + ' ' + enc.eqLaw + ' ' + coll + ' ' + agreeFact(ctx, [], nodupFact(list + '.map ' + key)) + ' ' +
            '(fun _x _rhx => ' + agreeFact(ctx, [item], valueFact(RULES + 'attrOf _rM _rm _x._id.key ' + leanString(attrName),
            enc.enc + ' _x.' + leanIdent(attrName))) + '))';
    }

    function agreeSupported(expr, ctx) {
        var parts = supportArgs(expr);
        var item = binderOf(ctx, parts.item);
        var scope = leanIdent(ctx.scopeType);
        var num = '(fun _n => _Numbered.number ' + scope + ' (⟨_n⟩ : _NodeId))';
        var missing = '(_Numbered.missing ' + scope + ')';
        var numOr = '(' + RULES + 'numOr ' + num + ' ' + missing + ')';
        var step = '(' + RULES + 'Links.step ' + numOr + ' ' + missing + ')';
        var ref = parts.reference ? '(some (' + leanString(parts.reference) + ', ' + leanString(parts.pointer) + '))' : 'none';
        var links = '(' + RULES + 'argument _rM _rm _rd [.node checked._id.key] (.var 0) ' + leanString(parts.connection) + ' ' +
            leanString(parts.evidence) + ' ' + ref + ')';
        function all(concept) {
            return {list: descendantsCollection(concept, 'checked'), key: '(fun _x : ' + leanIdent(concept) + ' => _x._id.key)',
                type: leanIdent(concept)};
        }
        function same(concept, part) {
            return agreeFact(ctx, [], sameFact(RULES + 'descendantsOf _rm _rd ' + leanString(concept) +
                ' checked._id.key', part.list + '.map ' + part.key));
        }
        var conn = all(parts.connection);
        var evidence = all(parts.evidence);
        var linkArrow = '(fun (_c : ' + conn.type + ') => _arrow ' + scope + ' (_c._pointers.lookup "src") (_c._pointers.lookup "dst"))';
        var arrows;
        var refs;
        var refArrow;
        if (!item) {
            notCovered('supported(...) of something other than a variable');
        }
        ctx.inv = true;
        var linkFact = agreeFact(ctx, [{lean: '_c', list: conn.list, hyp: '_rhc'}], '_arrow ' + scope +
            ' (_c._pointers.lookup "src") (_c._pointers.lookup "dst") = (' + RULES + 'linkArrow _rm _c._id.key).map ' + step);
        if (parts.reference) {
            refs = all(parts.reference);
            refArrow = '(fun (_r : ' + refs.type + ') => _arrow ' + scope + ' (some _r._id) (_r._pointers.lookup ' +
                leanString(parts.pointer) + '))';
            arrows = '(' + RULES + 'arrows_same ' + conn.key + ' ' + refs.key + ' ' + linkArrow + ' ' + refArrow + ' (' + RULES +
                'linkArrow _rm) (fun _n => (_n, ' + RULES + 'endOf _rm (_rm (.ptr _n ' + leanString(parts.pointer) + ')))) ' + step +
                ' ' + same(parts.connection, conn) + ' ' + same(parts.reference, refs) + ' (fun _c _rhc => ' + linkFact + ') ' +
                '(fun _r _rhr => ' + agreeFact(ctx, [{lean: '_r', list: refs.list, hyp: '_rhr'}], '_arrow ' + scope +
                ' (some _r._id) (_r._pointers.lookup ' + leanString(parts.pointer) + ') = some (' + step + ' (_r._id.key, ' + RULES +
                'endOf _rm (_rm (.ptr _r._id.key ' + leanString(parts.pointer) + '))))') + '))';
        } else {
            arrows = '(' + RULES + 'arrows_same\' ' + conn.key + ' ' + linkArrow + ' (' + RULES + 'linkArrow _rm) ' + step + ' ' +
                same(parts.connection, conn) + ' (fun _c _rhc => ' + linkFact + '))';
        }
        var evidenceProof = '(' + RULES + 'evidence_same ' + evidence.key + ' (fun (_e : ' + evidence.type + ') => _Numbered.number ' +
            scope + ' _e._id) ' + numOr + ' ' + same(parts.evidence, evidence) + ' (fun _e _rhe => ' +
            agreeFact(ctx, [{lean: '_e', list: evidence.list, hyp: '_rhe'}], '_Numbered.number ' + scope + ' _e._id = some (' +
            numOr + ' _e._id.key)') + '))';
        return '(' + RULES + 'ag_supported (' + supportName(parts) + ' checked) ' + num + ' ' + missing + ' _rinv ' + links +
            ' rfl (' + RULES + 'ev_var rfl) ' + arrows + ' ' + evidenceProof + ' ' +
            agreeFact(ctx, [], '∀ _n ∈ ' + links + '.nodes, ' + RULES + 'Numbered ' + num + ' ' + missing + ' _rinv _n = true') + ' ' +
            agreeFact(ctx, item.over, RULES + 'Numbered ' + num + ' ' + missing + ' _rinv ' + item.lean + '._id.key = true') + ')';
    }

    /*
     * `always`, `never` or `eventually` over discrete runs, as runsProp writes it. The facts: the step, start and state elements
     * are the same nodes as the raw model's, and each step leads between the same nodes and is forced or not alike.
     */
    function agreeRuns(expr, ctx) {
        var parts = runsParts(expr, ctx.env, ctx.types, ctx.scopeType);
        var decl = parts.decl;
        var scope = leanIdent(ctx.scopeType);
        var steps = [{lean: '_c', list: parts.stepL, hyp: '_rhc'}];
        var saved = {env: ctx.env, binders: ctx.binders};
        var binder;
        var body;
        function keyOf(concept) {
            return '(fun _x : ' + leanIdent(concept) + ' => _x._id.key)';
        }
        function same(concept, list) {
            return '(' + RULES + 'same_descendants rfl ' + agreeFact(ctx, [], sameFact(RULES + 'descendantsOf _rm _rd ' + leanString(concept) +
                ' checked._id.key', list + '.map ' + keyOf(concept))) + ')';
        }
        var edgeFact = agreeFact(ctx, steps, '_runEdge ' + scope + ' (_c._pointers.lookup "src") (_c._pointers.lookup "dst") = ' + RULES +
            'runArrow _rm _c._id.key');
        var forcedFact = agreeFact(ctx, steps, parts.forcedTest + ' _c = ' + RULES + 'isForced _rM _rm ' + declLean(decl) + ' _c._id.key');
        var hs = '(' + RULES + 'filterMap_same ' + keyOf(decl.step) + ' ' + parts.edge + ' (' + RULES + 'runArrow _rm) ' +
            same(decl.step, parts.stepL) + ' (fun _c _rhc => ' + edgeFact + '))';
        var hf = '(' + RULES + 'filter_filterMap_same ' + keyOf(decl.step) + ' ' + parts.forcedTest + ' (' + RULES + 'isForced _rM _rm ' +
            declLean(decl) + ') ' + parts.edge + ' (' + RULES + 'runArrow _rm) ' + same(decl.step, parts.stepL) + ' (fun _c _rhc => ' +
            forcedFact + ') (fun _c _rhc => ' + edgeFact + '))';
        binder = {name: decl.state.name, lean: parts.variable, typeName: leanIdent(decl.state.of), list: parts.stateL,
            hyp: '_rh' + (ctx.hyps++)};
        binder.over = [binder];
        ctx.env = {model: ctx.env.model, vars: Object.create(ctx.env.vars)};
        ctx.env.vars[decl.state.name] = {lean: parts.variable, typeName: decl.state.of};
        ctx.binders = [binder].concat(ctx.binders);
        body = agreeProp(parts.bodyExpr, ctx);
        ctx.env = saved.env;
        ctx.binders = saved.binders;
        return '(' + RULES + (parts.eventually ? 'ag_eventually ' : 'ag_always ') + declLean(decl) + ' ' + keyOf(decl.state.of) + ' ' + hs + ' ' + hf + ' ' +
            same(decl.start, parts.startL) + ' ' + same(decl.state.of, parts.stateL) + ' (fun ' + parts.variable + ' ' + binder.hyp +
            ' => ' + body + '))';
    }

    // A proof of `P ↔ Holds ...`, where P is what translateProp writes for expr. Follows translateProp case by case.
    function agreeProp(expr, ctx) {
        var left;
        var right;
        var enc;
        if (expr.k === 'bool') {
            return RULES + (expr.v ? 'ag_true' : 'ag_false');
        }
        if (expr.k === 'not') {
            return '(' + RULES + 'ag_not ' + agreeProp(expr.expr, ctx) + ')';
        }
        if (expr.k === 'quant') {
            return agreeQuant(expr, ctx, true);
        }
        if (expr.k === 'call' && expr.name === 'unique') {
            return agreeUnique(expr, ctx);
        }
        if (expr.k === 'call' && expr.name === 'supported') {
            return agreeSupported(expr, ctx);
        }
        if (expr.k === 'runs') {
            return agreeRuns(expr, ctx);
        }
        if (expr.k === 'call' && (expr.name === 'reachableStd' || expr.name === 'reachableBy' ||
                (helpers[expr.name] && helpers[expr.name].returns === 'Prop'))) {
            return notCovered(describeForm(expr));
        }
        if (expr.k === 'bin') {
            if (expr.op === 'and' || expr.op === 'or' || expr.op === 'implies') {
                return '(' + RULES + {and: 'ag_and ', or: 'ag_or ', implies: 'ag_imp '}[expr.op] + agreeProp(expr.left, ctx) + ' ' +
                    agreeProp(expr.right, ctx) + ')';
            }
            if ((expr.op === 'in' || expr.op === '==' || expr.op === '!=') && byIds(expr, ctx.env, ctx.types, ctx.scopeType)) {
                return agreeIds(expr, ctx);
            }
            if (['==', '!=', '<', '>', '<=', '>='].indexOf(expr.op) !== -1 && comparable(expr, ctx.env, ctx.types)) {
                left = agreeTerm(expr.left, ctx);
                right = agreeTerm(expr.right, ctx);
                if (expr.op !== '==' && expr.op !== '!=') {
                    return agreeOrder(expr, left, right);
                }
                // A Nat literal is read at the attribute's type, Int.
                enc = left.literal && !right.literal ? right.enc : left.enc;
                return '(' + RULES + (expr.op === '==' ? 'ag_eq ' : 'ag_ne ') + enc.enc + ' ' + enc.eqLaw + ' ' + left.proof + ' ' +
                    right.proof + ')';
            }
        }
        return agreeBool(expr, ctx);
    }

    // `<`, `<=`, `>` or `>=` on integers: a literal is read at the other side's type, Int.
    function agreeOrder(expr, left, right) {
        var kind = left.literal && !right.literal ? right.enc.kind : left.enc.kind;
        var other = left.literal && !right.literal ? left : right;
        if (kind !== 'Int' || (other.enc.kind !== 'Int')) {
            return notCovered('`' + expr.op + '` on values other than whole numbers');
        }
        return '(' + RULES + {'<': 'ag_lt ', '<=': 'ag_le ', '>': 'ag_gt ', '>=': 'ag_ge '}[expr.op] + left.proof + ' ' + right.proof + ')';
    }

    // A proof of `(B = true) ↔ Holds ...`, where B is what translateExpr writes for expr. Follows translateExpr.
    function agreeBool(expr, ctx) {
        var value;
        var owner;
        var left;
        var right;
        var enc;
        if (expr.k === 'bool') {
            return 'Iff.rfl';
        }
        if (expr.k === 'not') {
            return '(' + RULES + 'bg_not ' + agreeBool(expr.expr, ctx) + ')';
        }
        if (expr.k === 'attr' && ['parent', 'children', 'siblings'].indexOf(expr.name) === -1) {
            value = agreeTerm(expr, ctx);
            if (value.enc.kind !== 'Bool') {
                return notCovered('a value that is not true or false, used as a condition');
            }
            return '(' + RULES + 'ag_flag ' + value.proof + ')';
        }
        if (expr.k === 'call' && expr.name === 'isInt') {
            return '(' + RULES + 'ag_flag ' + agreeTerm(expr, ctx).proof + ')';
        }
        if (expr.k === 'bin' && ['<', '<=', '>', '>='].indexOf(expr.op) !== -1) {
            return '(' + RULES + 'bg_decide ' + agreeOrder(expr, agreeTerm(expr.left, ctx), agreeTerm(expr.right, ctx)) + ')';
        }
        if (expr.k === 'call' && expr.name === 'isSet') {
            owner = expr.args[0] && expr.args[0].k === 'ptr' ? binderOf(ctx, expr.args[0].expr) : null;
            if (!owner) {
                return notCovered('isSet through a pointer');
            }
            var pname = leanString(expr.args[0].name);
            return '(' + RULES + 'ag_isSet rfl ' + agreeFact(ctx, owner.over, RULES + 'setPtr _rm ' + owner.lean + '._id.key ' + pname +
                ' = ((' + owner.lean + ')._pointers.any (fun p => p.1 == ' + pname + ') || (' + owner.lean +
                ')._nullPointers.contains ' + pname + ')') + ')';
        }
        if (expr.k === 'quant') {
            // `one` is written `decide (ExactlyOne ...)` inside a value.
            return expr.q === 'one' ? '(' + RULES + 'bg_decide ' + agreeQuant(expr, ctx, true) + ')' : agreeQuant(expr, ctx, false);
        }
        if (expr.k === 'bin') {
            if (expr.op === 'implies') {
                return '(' + RULES + 'bg_imp ' + agreeBool(expr.left, ctx) + ' ' + agreeBool(expr.right, ctx) + ')';
            }
            if ((expr.op === '==' || expr.op === '!=') && (expr.left.k === 'null' || expr.right.k === 'null')) {
                value = expr.left.k === 'null' ? expr.right : expr.left;
                owner = value.k === 'ptr' && !optionValued(value.expr) ? binderOf(ctx, value.expr) : null;
                if (!owner) {
                    return notCovered(value.k === 'ptr' && !optionValued(value.expr) ? 'null tested on something other than a variable' :
                        'null tested through a pointer');
                }
                var name = leanString(value.name);
                return '(' + RULES + (expr.op === '!=' ? 'ag_has' : 'ag_none') + ' rfl ' + agreeFact(ctx, owner.over, RULES + 'hasTarget _rm ' +
                    owner.lean + '._id.key ' + name + ' = ((' + owner.lean + ')._pointers.any fun p => p.1 == ' + name + ')') + ')';
            }
            if (expr.op === 'in') {
                return agreeIn(expr, ctx, false);
            }
            if ((expr.op === '==' || expr.op === '!=') && byIds(expr, ctx.env, ctx.types, ctx.scopeType)) {
                return notCovered('elements compared by id inside a value');
            }
            if (expr.op === 'and' || expr.op === 'or') {
                return '(' + RULES + (expr.op === 'and' ? 'bg_and ' : 'bg_or ') + agreeBool(expr.left, ctx) + ' ' +
                    agreeBool(expr.right, ctx) + ')';
            }
            if (expr.op === '==' || expr.op === '!=') {
                left = agreeTerm(expr.left, ctx);
                right = agreeTerm(expr.right, ctx);
                enc = comparedEncoding(left, right, ctx);
                return '(' + RULES + (expr.op === '==' ? 'ag_beq ' : 'ag_bne ') + enc.enc + ' ' + enc.beqLaw + ' ' + left.proof + ' ' +
                    right.proof + ')';
            }
        }
        return notCovered(describeForm(expr));
    }

    /**
     * X_faithful, X_rule and X_agrees for one rule, or the reason its translation cannot be checked yet.
     * `params` are the def's own parameters, after `(checked : Scope)`.
     */
    function agreement(constraint, types, scopeType, binders) {
        var name = leanIdent(constraint.name);
        var rule;
        var proof;
        var ctx = agreeContext(types, scopeType);
        try {
            rule = ruleData(constraint.body, []);
            proof = agreeProof(constraint.body, ctx);
        } catch (err) {
            if (!err.notCovered) {
                throw err;
            }
            return {name: constraint.name, covered: false, reason: err.message};
        }
        var meta = '(_rM : ' + RULES + 'Meta) (_rm : ' + RULES + 'Model) (_rd : Nat)' + (ctx.inv ? ' (_rinv : Nat → Nat)' : '');
        var params = ' (checked : ' + leanIdent(scopeType) + ')' + (binders ? ' ' + binders : '');
        var args = '_rM _rm _rd' + (ctx.inv ? ' _rinv' : '') + ' checked';
        var faithful = leanIdent(constraint.name + '_faithful');
        return {
            name: constraint.name,
            covered: true,
            theorem: constraint.name + '_agrees',
            checks: ctx.checks,
            inv: ctx.inv,
            source: [
                '/-- What ' + name + '_agrees needs of a model: it has the same elements, values and links as the generated one, ' +
                    'where the rule reads them. -/',
                'structure ' + faithful + ' ' + meta + params + ' : Prop where'
            ].concat(ctx.facts.length ? ctx.facts : ['  _none : True']).concat([
                '',
                '/-- ' + name + ' as data: what it means is `WebGMELean.Rules.Holds` of this. -/',
                'def ' + leanIdent(constraint.name + '_rule') + ' : ' + RULES + 'Rule :=',
                '  ' + rule,
                '',
                '/-- The generated ' + name + ' holds exactly when the rule does, in every model with the facts of ' + faithful + '. -/',
                'theorem ' + leanIdent(constraint.name + '_agrees') + ' ' + meta + params + ' (_rf : ' + faithful + ' ' + args + ') :',
                '    ' + name + ' checked ↔ ' + RULES + 'Holds _rM _rm _rd [.node checked._id.key] ' + leanIdent(constraint.name + '_rule') +
                    ' := by',
                '  unfold ' + name + ' ' + leanIdent(constraint.name + '_rule'),
                '  exact ' + proof,
                '',
                '/-- Read from the text of the rule set by `WebGMELean.Parse`, the rule is ' + name + '_rule. -/',
                'theorem ' + leanIdent(constraint.name + '_parsed') + ' : WebGMELean.Parse.ruleOf _ruleText ' + leanString(constraint.name) +
                    ' _ruleRuns = some ' + leanIdent(constraint.name + '_rule') + ' := by decide +kernel',
                ''
            ]).join('\n')
        };
    }

    /*
     * The second level of a rule about continuous runs (docs/always.md): what its theory can read of the generated model is what
     * WebGME holds. For the scope and each concept the theory reads, the elements are the same nodes, and each has the same
     * attributes, pointers and parent. Task 3 proves these facts for the model (meaningModule). The theory's equations, and its law,
     * are the expert's and stay trusted.
     */
    function readsAgreement(constraint, record, theories, types, scopeType) {
        var theory = theories.filter(function (item) { return item.name === record.theory; })[0];
        var ctx = agreeContext(types, scopeType);
        var scope = leanIdent(scopeType);
        var concepts = [scopeType];
        var name = leanIdent(constraint.name + '_reads');
        var skipped = [];
        (theory.reads || []).forEach(function (concept) {
            if (concepts.indexOf(concept) === -1) {
                concepts.push(concept);
            }
        });
        concepts.forEach(function (concept) {
            var list = concept === scopeType ? null : descendantsCollection(concept, 'checked');
            var x = list ? '_x' : 'checked';
            var over = list ? [{lean: '_x', list: list, hyp: '_rhx'}] : [];
            var attributes = ['name'];
            if (list) {
                agreeFact(ctx, [], sameFact(RULES + 'descendantsOf _rm _rd ' + leanString(concept) + ' checked._id.key',
                    list + '.map (fun _x : ' + leanIdent(concept) + ' => _x._id.key)'));
                agreeFact(ctx, over, '(' + x + '._parent.all fun _q => (_rm (.kids _q.key)).list.contains ' + x + '._id.key) = true');
            }
            inherited(types, concept, 'attributes').forEach(function (attribute) {
                if (attributes.indexOf(attribute.name) === -1 && attribute.name.charAt(0) !== '_') {
                    attributes.push(attribute.name);
                }
            });
            attributes.forEach(function (attribute) {
                agreeFact(ctx, over, valueFact(RULES + 'attrOf _rM _rm ' + x + '._id.key ' + leanString(attribute),
                    encoding(attributeKind(concept, attribute, types)).enc + ' ' + x + '.' + leanIdent(attribute)));
            });
            inherited(types, concept, 'pointers').forEach(function (pointer) {
                var kind;
                if (pointer.name === 'base') {
                    return;
                }
                try {
                    kind = pointerKind(concept, pointer.name, types);
                } catch (err) {
                    if (!err.notCovered) {
                        throw err;
                    }
                    skipped.push(concept + '->' + pointer.name);
                    return;
                }
                agreeFact(ctx, over, valueFact(RULES + 'target _rM _rm ' + x + '._id.key ' + leanString(pointer.name), RULES + 'Val.opt (' +
                    x + '.' + leanIdent(pointer.name) + '.map fun _y => .node ' + (kind === 'ids' ? '_y.key' : '_y._id.key') + ')'));
            });
        });
        return {
            name: constraint.name,
            covered: false,
            reason: '`always` over continuous runs: the theory ' + theory.name + ' is trusted; what it reads is checked (' + name + ')' +
                (skipped.length ? ', except ' + skipped.join(', ') : ''),
            reads: {
                theorem: constraint.name + '_reads_raw',
                checks: ctx.checks,
                source: ['/-- What the theory ' + theory.name + ' reads of the model for ' + leanIdent(constraint.name) +
                    ': the same elements, values, links and parents as WebGME holds. -/',
                    'structure ' + name + ' (_rM : ' + RULES + 'Meta) (_rm : ' + RULES + 'Model) (_rd : Nat) (checked : ' + scope + ') ' +
                    concepts.filter(function (concept) { return concept !== scopeType; }).map(function (concept) {
                        return '[_Descendants ' + scope + ' ' + leanIdent(concept) + ']';
                    }).join(' ') + ' : Prop where'].concat(ctx.facts.length ? ctx.facts : ['  _none : True'], ['']).join('\n')
            }
        };
    }

    function agreeProof(expr, ctx) {
        return agreeProp(expr, ctx);
    }

    // ---- Task 3: the model as WebGME reports it, and each rule's facts proved for it ----

    // An attribute value as a `Val`, read by the attribute's type in the META. A value that is not given is unset.
    function rawValue(value, leanType) {
        var number;
        if (value === null) {
            return '.null';
        }
        if (value === undefined) {
            return null;
        }
        if (leanType === 'Bool' || (!leanType && typeof value === 'boolean')) {
            return '(.bool ' + (value === true || value === 'true' ? 'true' : 'false') + ')';
        }
        if (leanType === 'Int' || leanType === 'Float' || (!leanType && typeof value === 'number')) {
            if (value === '') {
                return null;
            }
            number = Number(value);
            if (!isFinite(number)) {
                return null;
            }
            if (leanType === 'Int' || (!leanType && Number.isInteger(number))) {
                return Number.isInteger(number) ? '(.int (' + number + '))' : null;
            }
            return '(.num (' + String(number) + '))';
        }
        return '(.str ' + leanString(String(value)) + ')';
    }

    function rawDefault(leanType) {
        return {Int: '(.int 0)', Float: '(.num 0)', Bool: '(.bool false)'}[leanType] || '(.str "")';
    }

    // The concepts a concept is: its bases and mixins, as META rules read them.
    function conceptsOf(types, name) {
        var found = [];
        var queue = [name];
        var current;
        while (queue.length) {
            current = queue.shift();
            if (!current || found.indexOf(current) !== -1 || !types[current]) {
                continue;
            }
            found.push(current);
            queue.push(types[current].baseType);
            (types[current].mixins || []).forEach(function (mixin) { queue.push(mixin); });
        }
        return found.slice(1);
    }

    var METAMODEL = 'WebGMELean.Metamodel.';

    // A value as WebGME stores it, as `WebGMELean.Metamodel.JsVal`.
    function jsValTerm(value) {
        if (typeof value === 'string') {
            return '(.str ' + leanString(value) + ')';
        }
        if (typeof value === 'number') {
            return '(.num ' + leanString(String(value)) + ')';
        }
        if (typeof value === 'boolean') {
            return '(.bool ' + value + ')';
        }
        return '(.other ' + leanString(String(value)) + ')';
    }

    /**
     * The tables of the META check (lean/WebGMELean/Metamodel.lean): the concepts as WebGME's core reports them
     * (metaLanguage.readMetaRules), by number; the nodes of the checked part with what `checkNode` reads of them; the
     * concept of every node they lead to. Nothing here comes from the generated structures.
     *
     * @param {object} meta - {concepts, facts: node id to metaLanguage.nodeMetaFacts, typeOf: path to concept path}
     * @param {object[]} nodes - the described nodes of the checked part
     */
    function emitMetaTables(meta, nodes) {
        var paths = Object.keys(meta.concepts).sort();
        var number = {};
        var entries = 0;
        var byId = {};
        paths.forEach(function (conceptPath, i) {
            number[conceptPath] = i;
        });
        nodes.forEach(function (node) {
            byId[node.id] = node;
        });
        function conceptOf(conceptPath) {
            return number[conceptPath] === undefined ? paths.length : number[conceptPath];
        }
        function optional(value, term) {
            return value === null || value === undefined ? 'none' : '(some ' + term(value) + ')';
        }
        function items(list) {
            return listTerm(list.map(function (item) {
                return '⟨' + optional(number[item.target], String) + ', ' + intTerm(item.min) + ', ' + intTerm(item.max) + '⟩';
            }));
        }
        function intTerm(value) {
            var n = isFinite(value) ? Math.trunc(value) : -1;
            return n < 0 ? '(' + n + ')' : String(n);
        }
        var decls = paths.map(function (conceptPath) {
            var concept = meta.concepts[conceptPath];
            var mixins = (concept.mixins || []).filter(function (mixin) { return number[mixin] !== undefined; });
            entries += mixins.length + (concept.base ? 1 : 0);
            return [number[conceptPath], '⟨' + leanString(concept.name || '') + ', ' +
                optional(number[concept.base], String) + ', ' + listTerm(mixins.map(function (mixin) {
                    return String(number[mixin]);
                })) + ', ' + items(concept.children || []) + ', ' +
                listTerm(Object.keys(concept.rels || {}).sort().map(function (name) {
                    var rel = concept.rels[name];
                    return '(' + leanString(name) + ', ⟨' + items(rel.items) + ', ' + optional(rel.max, intTerm) + '⟩)';
                })) + ', ' +
                listTerm(Object.keys(concept.attrs || {}).sort().map(function (name) {
                    var attr = concept.attrs[name];
                    return '(' + leanString(name) + ', ⟨' + leanString(attr.type) + ', ' +
                        optional(attr.enum, function (values) { return listTerm(values.map(jsValTerm)); }) + ', ' +
                        optional(attr.min, function (value) { return leanString(String(value)); }) + ', ' +
                        optional(attr.max, function (value) { return leanString(String(value)); }) + ', ' +
                        optional(attr.regexp, leanString) + ', ' + (attr.readonly ? 'true' : 'false') + '⟩)';
                })) + ', ' + listTerm((concept.aspects || []).map(leanString)) + '⟩'];
        });
        var checked = nodes.filter(function (node) { return meta.facts[node.id]; });
        var info = checked.map(function (node) {
            var facts = meta.facts[node.id];
            return [idKey(node), '⟨' + conceptOf(facts.concept) + ', ' + facts.skip + ', ' + facts.isMeta + ', ' +
                listTerm((node.children || []).map(idNumber)) + ', ' +
                listTerm(Object.keys(node.pointers || {}).sort().filter(function (name) {
                    return node.pointers[name] !== undefined;
                }).map(function (name) {
                    var target = node.pointers[name];
                    return '(' + leanString(name) + ', ' + (target === null ? 'none' : '(some ' + idNumber(target) + ')') + ')';
                })) + ', ' +
                listTerm(Object.keys(node.sets || {}).sort().map(function (name) {
                    return '(' + leanString(name) + ', ' + listTerm((node.sets[name] || []).map(idNumber)) + ')';
                })) + ', ' +
                listTerm(Object.keys(node.attributes || {}).sort().filter(function (name) {
                    return node.attributes[name] !== undefined;
                }).map(function (name) {
                    return '(' + leanString(name) + ', ' + jsValTerm(node.attributes[name]) + ')';
                })) + ', ' + listTerm(facts.own.map(leanString)) + ', ' + listTerm(facts.crossCuts.map(leanString)) + '⟩'];
        });
        var types = {};
        checked.forEach(function (node) {
            types[node.id] = conceptOf(meta.facts[node.id].concept);
        });
        Object.keys(meta.typeOf || {}).forEach(function (nodePath) {
            if (types[nodePath] === undefined && meta.typeOf[nodePath] !== null && number[meta.typeOf[nodePath]] !== undefined &&
                    Object.prototype.hasOwnProperty.call(guids, nodePath)) {
                types[nodePath] = number[meta.typeOf[nodePath]];
            }
        });
        return {
            source: treeDef('_declTree', METAMODEL + 'Decl', decls) +
                'def _mm : ' + METAMODEL + 'Meta := ⟨_declTree.find, ' + (paths.length + entries + 2) + '⟩\n\n' +
                treeDef('_infoTree', METAMODEL + 'MNode', info) +
                treeDef('_typeTree', 'Nat', Object.keys(types).map(function (nodePath) {
                    return [nodePath, String(types[nodePath])];
                })) +
                'def _metaKeys : List Nat := ' + listTerm(checked.map(function (node) { return idNumber(node.id); })) + '\n',
            nodes: checked.map(function (node) {
                return {id: node.id, name: node.name || '', concept: meta.facts[node.id].concept};
            }),
            concepts: meta.concepts,
            // Names of the nodes outside the checked part, for messages.
            names: meta.names || {}
        };
    }

    /**
     * A language's META as Lean tables, with no model (for checking languages): the module, and the theorem that
     * every concept's bases and mixins can be followed to the end (so `violations` never reports `tooDeep`).
     *
     * @param {object} concepts - metaLanguage.readMetaRules
     * @param {string} namespace
     */
    function metaLanguageModule(concepts, namespace) {
        var tables = emitMetaTables({concepts: concepts, facts: {}, typeOf: {}}, []);
        var count = Object.keys(concepts).length;
        return ['import WebGMELean.Metamodel', '', 'namespace ' + namespace, '', 'set_option maxRecDepth 100000', ''].concat(
            TREE_PRELUDE, [tables.source,
                'theorem _concepts_resolve : (List.range ' + count + ').all (fun c => (' + METAMODEL +
                    'walk _mm.decl _mm.fuel [c] []).isSome) = true := by decide +kernel',
                '#print axioms _concepts_resolve', '', 'end ' + namespace, '']).join('\n');
    }

    var META_LINE = 'WEBGME_META';

    /**
     * The modules of the META check. `facts`: the tables (Generated.MetaFacts). `eval`: prints each node's violations
     * as Lean finds them by evaluation, which is not a proof; `theorems` (metaTheoremModule) then states exactly
     * those, and the kernel checks them.
     */
    function metaModules(program) {
        var ns = program.namespace;
        var call = METAMODEL + 'violations _mm _infoTree.find _typeTree.find';
        return {
            facts: ['import WebGMELean.Metamodel', '', 'namespace ' + ns, '', 'set_option maxRecDepth 100000', ''].concat(
                TREE_PRELUDE, [program.meta.source, 'end ' + ns, '']).join('\n'),
            eval: ['import Generated.MetaFacts', '', 'namespace ' + ns, '', 'set_option maxRecDepth 100000', '',
                '#eval _metaKeys.forM fun k => do',
                '  let vs := ' + call + ' k',
                '  for v in vs do IO.println s!"' + META_LINE + ' {k} {(repr v).pretty 1000000}"',
                '  IO.println s!"' + META_LINE + '_END {k} {vs.length}"',
                '', 'end ' + ns, ''].join('\n')
        };
    }

    // Lean's printing of a string literal back to its text.
    function unquoteLean(text) {
        return JSON.parse('"' + text.replace(/\\x([0-9a-fA-F]{2})/g, '\\u00$1').replace(/\\u\{([0-9a-fA-F]+)\}/g,
            function (all, hex) { return String.fromCodePoint(parseInt(hex, 16)).replace(/"/g, '\\"'); }) + '"');
    }

    /**
     * Per node, the violations the evaluation printed, as Lean terms and as parts, keyed by node id. Null for a node
     * whose list did not end (the run stopped).
     */
    function readMetaEval(program, output) {
        var byKey = {};
        var ends = {};
        var idOfKey = {};
        program.meta.nodes.forEach(function (node) {
            idOfKey[BigInt('0x' + idHex(node.id)).toString()] = node.id;
        });
        String(output || '').split('\n').forEach(function (line) {
            var match = new RegExp('^' + META_LINE + ' (\\d+) (.*)$').exec(line);
            var end = new RegExp('^' + META_LINE + '_END (\\d+) (\\d+)$').exec(line);
            if (match) {
                (byKey[match[1]] = byKey[match[1]] || []).push(match[2]);
            } else if (end) {
                ends[end[1]] = Number(end[2]);
            }
        });
        var found = {};
        Object.keys(idOfKey).forEach(function (key) {
            var list = byKey[key] || [];
            found[idOfKey[key]] = ends[key] === list.length ? list : null;
        });
        return found;
    }

    // One violation, from Lean's printing of it: its kind and arguments.
    function violationParts(term) {
        var kind = (/Violation\.(\w+)/.exec(term) || [])[1] || '';
        var strings = [];
        var rest = term.replace(/"((?:[^"\\]|\\.)*)"/g, function (all, inner) {
            strings.push(unquoteLean(inner));
            return '""';
        });
        var place = /Place\.(pointer|set|children)/.exec(rest);
        // Node keys are GUIDs as numbers, too large for a JavaScript number: kept as digits.
        var numbers = rest.replace(/^[^ ]*/, '').replace(/\([^()]*Place[^()]*\)/, '').match(/-?\d+/g) || [];
        return {kind: kind, place: place ? place[1] : null, strings: strings, numbers: numbers};
    }

    // What a violation says, in the words of WebGME's META check where it has them.
    function violationText(program, node, parts, pathOfKey, nodesById) {
        var concept = program.meta.concepts[node.concept] || {};
        var name = parts.strings[0];
        function nodeLabel(key) {
            var nodePath = pathOfKey[key];
            var other = nodePath && nodesById[nodePath];
            var otherName = other ? other.name : program.meta.names[nodePath];
            return '"' + (otherName !== undefined ? otherName : nodePath || key) + '" [' + (nodePath || key) + ']';
        }
        function where() {
            return parts.place === 'pointer' ? '"' + name + '" target' : parts.place === 'set' ? '"' + name + '"-members' :
                'children';
        }
        function itemName(index) {
            var list = parts.place === 'children' ? concept.children : ((concept.rels || {})[name] || {}).items;
            var item = (list || [])[Number(index)];
            var target = item && program.meta.concepts[item.target];
            return target ? target.name : item ? item.target : '?';
        }
        switch (parts.kind) {
        case 'unknownConcept': return 'Its concept is not in the META.';
        case 'tooDeep': return 'Its bases and mixins could not be followed to the end.';
        case 'illegalPointer': return 'Illegal pointer "' + name + '".';
        case 'illegalSet': return 'Illegal set "' + name + '".';
        case 'illegalNode':
            return 'Illegal node ' + nodeLabel(parts.numbers[0]) + (parts.place === 'pointer' ? ' as ' : ' among ') + where() + '.';
        case 'unknownNode':
            return 'The concept of ' + nodeLabel(parts.numbers[0]) + ', among its ' + where() + ', was not read.';
        case 'fewer':
            return 'Fewer ' + where() + ' (' + itemName(parts.numbers[0]) + ') than needed - there should be ' + parts.numbers[1] +
                ' but only ' + parts.numbers[2] + ' found.';
        case 'more':
            return 'More ' + where() + ' (' + itemName(parts.numbers[0]) + ') than allowed - there can only be ' + parts.numbers[1] +
                ' but ' + parts.numbers[2] + ' found.';
        case 'illegalAttribute': return 'Illegal attribute "' + name + '".';
        case 'readOnly': return 'Read-only attribute "' + name + '" value has been set for a non-meta node!';
        case 'invalidValue':
            return 'Attribute "' + name + '" has invalid value "' + String((nodesById[node.id].attributes || {})[name]) + '".';
        case 'regexpNotCovered':
            return 'Attribute "' + name + '": its regular expression uses syntax that Lean does not read yet, so its value ' +
                'was not checked.';
        default: return 'META violation ' + parts.kind + '.';
        }
    }

    /**
     * The theorems of the META check, one per node: exactly the violations the evaluation found (readMetaEval). A node
     * with no finished list gets no theorem.
     */
    function metaTheoremModule(program, found) {
        var ns = program.namespace;
        var call = METAMODEL + 'violations _mm _infoTree.find _typeTree.find';
        var lines = ['import Generated.MetaFacts', '', 'namespace ' + ns, '', 'set_option maxRecDepth 100000',
            'set_option maxHeartbeats 0', ''];
        var nodes = [];
        program.meta.nodes.forEach(function (node) {
            var list = found[node.id];
            var term = nodeTerm({id: node.id}, program.meta.rootId);
            if (!list) {
                return;
            }
            var theorem = '_meta_' + (term === 'checkedModel' ? 'checked' : term);
            nodes.push({id: node.id, theorem: theorem, line: lines.length + 1, violations: list});
            lines.push('theorem ' + leanIdent(theorem) + ' :', '    ' + call + ' ' + idNumber(node.id) + ' =',
                '      ' + listTerm(list) + ' := by decide +kernel', '#print axioms ' + leanIdent(theorem));
        });
        lines.push('', 'end ' + ns, '');
        return {source: lines.join('\n'), nodes: nodes};
    }

    /**
     * The META verdicts, as theorem results (kind 'meta'), from the run of metaTheoremModule: per node, `proved` with
     * no violation, `failed` with the violations (and the theorem that names them, `refutedBy`), `unknown` when only
     * a regular expression was not read, or when Lean did not accept the theorem.
     */
    function metaResults(program, module, log, nodesById) {
        var failedLines = {};
        var pathOfKey = {};
        Object.keys(guids).forEach(function (nodePath) {
            pathOfKey[BigInt('0x' + guids[nodePath]).toString()] = nodePath;
        });
        String(log || '').split('\n').forEach(function (line) {
            var match = /:(\d+):\d+: error/.exec(line);
            if (match) {
                failedLines[Number(match[1])] = true;
            }
        });
        return module.nodes.map(function (entry) {
            var node = program.meta.nodes.filter(function (item) { return item.id === entry.id; })[0];
            var said = axiomsOf(log, entry.theorem);
            var proved = !failedLines[entry.line] && !failedLines[entry.line + 1] && !failedLines[entry.line + 2] && said && !said.length;
            var parts = entry.violations.map(violationParts);
            var texts = parts.map(function (part) { return violationText(program, node, part, pathOfKey, nodesById); });
            var real = parts.filter(function (part) { return part.kind !== 'regexpNotCovered'; });
            var result = {name: entry.theorem, kind: 'meta', node: entry.id, violations: texts};
            if (!proved) {
                return Object.assign(result, {status: 'unknown', statement: 'Lean did not accept the META check of this element.'});
            }
            if (!parts.length) {
                return Object.assign(result, {status: 'proved'});
            }
            return Object.assign(result, {status: real.length ? 'failed' : 'unknown', statement: texts.join(' '),
                refutedBy: real.length ? entry.theorem : undefined, brokenBy: real.length ? [entry.id] : undefined});
        });
    }

    // `_raw` and `_rawMeta`: the nodes as WebGME reports them (model.json), keyed by path, with WebGME's names of
    // concepts, attributes and pointers. Nothing here is read from the generated structures. A concept no node has
    // is left out of `_rawMeta`, which would read it as allowing any target; no question about it is asked.
    function emitRaw(nodes, types) {
        // `Meta` is asked only about the concepts of nodes: a target outside the checked part is not read.
        var typeNames = Object.keys(types).filter(function (name) {
            return nodes.some(function (node) { return node.metaType === name; });
        }).sort();
        function pair(name, value) {
            return '(' + leanString(name) + ', ' + value + ')';
        }
        function attributeTypes(metaType) {
            var found = {name: 'String'};
            inherited(types, metaType, 'attributes').forEach(function (attribute) {
                found[attribute.name] = attribute.leanType || 'String';
            });
            return found;
        }
        // A node's parent is the node of the checked part that lists it among its children.
        var parents = {};
        nodes.forEach(function (node) {
            (node.children || []).forEach(function (childId) {
                parents[childId] = node.id;
            });
        });
        var tree = treeDef('_rawTree', RULES + 'RawNode', nodes.map(function (node) {
            var kinds = attributeTypes(node.metaType);
            var attrs = Object.keys(node.attributes || {}).sort().map(function (name) {
                var value = rawValue(node.attributes[name], kinds[name]);
                return value === null ? null : pair(name, value);
            }).filter(Boolean);
            var ptrs = Object.keys(node.pointers || {}).sort().filter(function (name) {
                return node.pointers[name] !== undefined;
            }).map(function (name) {
                var target = node.pointers[name];
                return pair(name, target === null ? '.null' : '(.node ' + idNumber(target) + ')');
            });
            var sets = Object.keys(node.sets || {}).sort().map(function (name) {
                return pair(name, listTerm((node.sets[name] || []).map(idNumber)));
            });
            return [idKey(node), '⟨' + listTerm(typeChain(types, node.metaType).map(leanString)) + ', ' +
                listTerm((node.children || []).map(idNumber)) + ', ' + listTerm(attrs) + ', ' + listTerm(ptrs) + ', ' +
                listTerm(sets) + ', ' + (parents[node.id] !== undefined ? '(some ' + idNumber(parents[node.id]) + ')' : 'none') + '⟩'];
        }));
        return [
            '/-! The checked part of the project as WebGME reports it, for `WebGMELean.Rules`. -/',
            '',
            tree + 'def _raw : ' + RULES + 'Model := ' + RULES + 'table _rawTree.find',
            '',
            'def _rawMeta : ' + RULES + 'Meta := ' + RULES + 'metaOf',
            '  ' + listTerm(typeNames.map(function (name) {
                return pair(name, listTerm(conceptsOf(types, name).map(leanString)));
            })),
            '  ' + listTerm(typeNames.map(function (name) {
                return pair(name, listTerm(inherited(types, name, 'pointers').map(function (pointer) {
                    return pair(pointer.name, listTerm((pointer.targetTypes || []).map(leanString)));
                })));
            })),
            '  ' + listTerm(typeNames.map(function (name) {
                return pair(name, listTerm(inherited(types, name, 'attributes').map(function (attribute) {
                    return pair(attribute.name, rawDefault(attribute.leanType));
                })));
            })),
            ''
        ].join('\n');
    }

    // A fact's text, said of the checked model and the raw one instead of the parameters of X_faithful. String
    // literals are left alone.
    function forModel(text, depth, inverse) {
        return text.split(/("(?:[^"\\]|\\.)*")/).map(function (part, i) {
            return i % 2 ? part : part.replace(/(^|[^.\w])checked\b/g, '$1checkedModel').replace(/\b_rM\b/g, '_rawMeta')
                .replace(/\b_rm\b/g, '_raw').replace(/\b_rd\b/g, depth).replace(/\b_rinv\b/g, inverse);
        }).join('');
    }

    // The proof of one fact for this model: the kernel runs its check over every element of its binders.
    function factProof(item, depth, inverse) {
        var all;
        if (!item.lemma) {
            return 'by decide +kernel';
        }
        if (!item.over.length) {
            return item.lemma + ' (by decide +kernel)';
        }
        all = item.over.reduceRight(function (body, binder) {
            return '(' + forModel(binder.list, depth, inverse) + ').all fun ' + binder.lean + ' => ' + body;
        }, forModel(item.check, depth, inverse));
        return 'fun ' + item.over.map(function (binder) { return binder.lean + ' ' + binder.hyp; }).join(' ') + ' => ' +
            item.lemma + ' ' + item.over.reduce(function (inner, binder) {
                return '(List.all_eq_true.mp ' + inner + ' ' + binder.lean + ' ' + binder.hyp + ')';
            }, '(by decide +kernel : (' + all + ') = true)');
    }

    /**
     * Task 3 of the translation check: the rule's verdict, derived from what the rule means. Imports the checked
     * model (`importName`, compiled from Check.lean or Verdict.lean) and proves, for each covered rule with a
     * verdict, the facts of `X_faithful` about the raw model; with `X_agrees` and the verdict, that gives
     * `X_holds_by_meaning` (or `X_broken_by_meaning`): `Rules.Holds` (or its negation) of the rule as data, in the
     * model as WebGME reports it.
     *
     * @param {object} program - from buildProgram
     * @param {object} verdicts - rule name to 'holds' or 'broken', for the rules whose verdict theorem the module has
     * @param {string} importName - the module with the model and the verdict theorems
     * @returns {{source: string, facts: Array}} the module, and the line of each fact's proof
     */
    function meaningModule(program, verdicts, importName) {
        var items = (program.meaning && program.meaning.rules || []).filter(function (item) {
            return verdicts[item.name] === 'holds' || verdicts[item.name] === 'broken';
        });
        var reads = program.meaning && program.meaning.reads || [];
        var lines;
        var facts = [];
        if (!items.length && !reads.length) {
            return null;
        }
        lines = ['import WebGMELean.RulesFacts', 'import WebGMELean.Parse', 'import ' + importName, '', 'namespace ' + program.namespace, '',
            'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', ''].concat(AGREE_PRELUDE);
        if (items.length) {
            lines = lines.concat(program.meaning.text.split('\n'));
        }
        items.forEach(function (item) {
            lines = lines.concat(item.source.split('\n'));
        });
        reads.forEach(function (item) {
            lines = lines.concat(item.source.split('\n'));
        });
        lines = lines.concat(program.meaning.raw.split('\n'));
        reads.forEach(function (item) {
            lines.push('theorem ' + leanIdent(item.theorem) + ' : ' + leanIdent(item.name + '_reads') + ' _rawMeta _raw ' +
                program.meaning.depth + ' checkedModel := ⟨');
            if (!item.checks.length) {
                lines.push('  trivial');
            }
            item.checks.forEach(function (check, i) {
                facts.push({constraint: item.name, fact: '_f' + i, line: lines.length + 1});
                lines.push('  ' + factProof(check, program.meaning.depth, '(fun _i => (_fco _i)._id.key)') +
                    (i + 1 < item.checks.length ? ',' : ''));
            });
            lines.push('⟩', '#print axioms ' + leanIdent(item.theorem), '');
        });
        items.forEach(function (item) {
            var depth = program.meaning.depth;
            var inverse = '(fun _i => (_fco _i)._id.key)';
            var args = '_rawMeta _raw ' + depth + (item.inv ? ' ' + inverse : '') + ' checkedModel';
            var agrees = leanIdent(item.name + '_agrees');
            var holds = RULES + 'Holds _rawMeta _raw ' + depth + ' [.node checkedModel._id.key] ' + leanIdent(item.name + '_rule');
            lines.push('theorem ' + leanIdent(item.name + '_faithful_raw') + ' : ' + leanIdent(item.name + '_faithful') + ' ' +
                args + ' := ⟨');
            if (!item.checks.length) {
                lines.push('  trivial');
            }
            item.checks.forEach(function (check, i) {
                facts.push({constraint: item.name, fact: '_f' + i, line: lines.length + 1});
                lines.push('  ' + factProof(check, depth, inverse) + (i + 1 < item.checks.length ? ',' : ''));
            });
            lines.push('⟩', '');
            var byMeaning = leanIdent(item.name + (verdicts[item.name] === 'holds' ? '_holds_by_meaning' : '_broken_by_meaning'));
            var fromText = leanIdent(item.name + (verdicts[item.name] === 'holds' ? '_holds_from_text' : '_broken_from_text'));
            var heldBy = RULES + 'Holds _rawMeta _raw ' + depth + ' [.node checkedModel._id.key] _r';
            if (verdicts[item.name] === 'holds') {
                lines.push('theorem ' + byMeaning + ' : ' + holds + ' :=');
                lines.push('  (' + agrees + ' ' + args + ' ' + leanIdent(item.name + '_faithful_raw') + ').mp ' +
                    leanIdent(item.name + '_holds'));
            } else {
                lines.push('theorem ' + byMeaning + ' : ¬ ' + holds + ' :=');
                lines.push('  fun _h => ' + leanIdent(item.name + '_broken') + ' ((' + agrees + ' ' + args + ' ' +
                    leanIdent(item.name + '_faithful_raw') + ').mpr _h)');
            }
            lines.push('#print axioms ' + byMeaning, '');
            // The same about the rule that Lean reads from the text: the JavaScript parser is not needed for this.
            lines.push('theorem ' + fromText + ' : ∀ _r, WebGMELean.Parse.ruleOf _ruleText ' + leanString(item.name) + ' _ruleRuns = some _r → ' +
                (verdicts[item.name] === 'holds' ? '' : '¬ ') + heldBy + ' :=');
            lines.push('  fun _r _h => Option.some.inj (' + leanIdent(item.name + '_parsed') + '.symm.trans _h) ▸ ' + byMeaning);
            lines.push('#print axioms ' + fromText);
            lines.push('');
        });
        lines.push('end ' + program.namespace, '');
        return {source: lines.join('\n'), facts: facts};
    }

    /**
     * Per rule, whether its verdict was derived from what the rule means (meaningModule): `proved`, with the theorem;
     * `failed`, with the facts about the raw model that Lean did not accept; `not covered`, when the translation
     * check does not cover the rule; or `not checked`, when there was no verdict theorem to start from.
     */
    function meaningResults(program, verdicts, module, log) {
        var lines = String(log || '').split('\n');
        var failedLines = {};
        lines.forEach(function (line) {
            var match = /:(\d+):\d+: error/.exec(line);
            if (match) {
                failedLines[Number(match[1])] = true;
            }
        });
        return (program.agreements || []).map(function (item) {
            var theorem;
            var said;
            var failed;
            if (item.reads) {
                // A rule about continuous runs: its theory is trusted, and what the theory reads is checked.
                if (!module) {
                    return {constraint: item.name, status: 'not checked', reason: 'what the theory reads was not checked'};
                }
                said = axiomsOf(log, item.reads.theorem);
                if (said && !said.length) {
                    return {constraint: item.name, status: 'inputs proved', theorem: item.reads.theorem, reason: item.reason};
                }
                failed = module.facts.filter(function (fact) {
                    return fact.constraint === item.name && failedLines[fact.line];
                }).map(function (fact) { return fact.fact; });
                return {constraint: item.name, status: 'inputs failed', theorem: item.reads.theorem, reason: failed.length ?
                    'Lean did not accept ' + failed.join(', ') + ' of ' + item.name + '_reads about the raw model.' :
                    'Lean did not accept ' + item.reads.theorem + '.'};
            }
            if (!item.covered) {
                return {constraint: item.name, status: 'not covered', reason: item.reason};
            }
            if (!module || (verdicts[item.name] !== 'holds' && verdicts[item.name] !== 'broken')) {
                return {constraint: item.name, status: 'not checked', reason: 'no verdict theorem to start from'};
            }
            theorem = item.name + (verdicts[item.name] === 'holds' ? '_holds_by_meaning' : '_broken_by_meaning');
            said = axiomsOf(log, theorem);
            if (said && !said.length) {
                var fromText = item.name + (verdicts[item.name] === 'holds' ? '_holds_from_text' : '_broken_from_text');
                var read = axiomsOf(log, fromText);
                return read && !read.length ? {constraint: item.name, status: 'proved', theorem: fromText, fromText: true} :
                    {constraint: item.name, status: 'proved', theorem: theorem, fromText: false,
                        reason: 'Lean did not read this rule from the text of the rule set (' + item.name + '_parsed).'};
            }
            failed = module.facts.filter(function (fact) {
                return fact.constraint === item.name && failedLines[fact.line];
            }).map(function (fact) { return fact.fact; });
            return {constraint: item.name, status: 'failed', theorem: theorem, reason: failed.length ?
                'Lean did not accept ' + failed.join(', ') + ' of ' + item.name + '_faithful about the raw model.' :
                'Lean did not accept ' + theorem + '.'};
        });
    }

    /*
     * Task 5: the text of the rule set, as the user wrote it, and the runs its theory declares (the name of the state and which
     * runs count), for `WebGMELean.Parse.ruleOf`.
     */
    function textHeader(text, runs) {
        return ['/-- The rule set as written. -/', 'def _ruleText : String :=', '  ' + leanString(text), '',
            '/-- The runs that the theory of the language declares: the name of the state, and which runs count. -/',
            'def _ruleRuns : Option (String × ' + RULES + 'RunsDecl) := ' + runs, ''];
    }

    /**
     * Whether the files Lean checks were made from what the caller read from the project: the text of the rule set and the
     * model. The translation check ties the rule to the text Lean reads (X_parsed), and the generated model to the raw model
     * (X_faithful), but both are written by buildProgram from what it was handed. A change made before or at its start would
     * reach every later step alike, so the caller compares, with copies of its own, against the text of the files. `given`:
     * buildProgram's options, with copies of the text, nodes and GUIDs. Returns null, or the reason they differ.
     */
    // The nodes buildProgram writes into the raw model: all of them, or with Constraints only those the rules can read.
    function readFrom(given) {
        var nodes = given.nodes || [];
        var types = given.types || {};
        var parsed;
        var found;
        var reads = [];
        if (!given.constraintsOnly) {
            return nodes;
        }
        parsed = constraintCheck.parseText(given.text || '');
        parsed.constraints = desugar(constraintCheck.expandDefines(parsed));
        found = applyTheories(parsed, given.theories, types, given.scopeType).filter(function (theory) {
            return theory.functions || parsed.constraints.some(isAlways);
        });
        found.forEach(function (theory) {
            reads = reads.concat((theory.reads || []).filter(function (name) { return reads.indexOf(name) === -1; }));
        });
        parsed.constraints = applyRuns(parsed.constraints, found, types);
        return readableNodes(nodes, given.rootId, parsed.constraints, types, reads);
    }

    function givenDiffers(program, given) {
        var textDef = textHeader(given.text || '', 'none').slice(1, 3).join('\n') + '\n';
        var raw;
        if (program.agreeModule && program.agreeModule.indexOf(textDef) < 0 ||
                program.meaning && program.meaning.text.indexOf(textDef) < 0) {
            return 'The text of the rule set that Lean reads is not the text in the project.';
        }
        if (program.meaning) {
            try {
                setGuids(given.nodes || [], given.guids);
                raw = emitRaw(readFrom(given), given.types || {});
            } catch (err) {
                return 'The model read from the project cannot be written for Lean: ' + err.message;
            }
            if (raw !== program.meaning.raw) {
                return 'The model that Lean checks is not the model read from the project.';
            }
        }
        return null;
    }

    // `_NodeId` is a structure around its number: equal ids have equal numbers, and `==` compares the numbers.
    var AGREE_PRELUDE = [
        'theorem _key_inj (a b : _NodeId) : a = b ↔ a.key = b.key := by',
        '  cases a; cases b; simp',
        '',
        'theorem _beq_key (a b : _NodeId) : (a == b) = (a.key == b.key) := by',
        '  apply Bool.eq_iff_iff.mpr; simp [_key_inj]',
        ''
    ];

    function buildProgram(options) {
        var domainSource = String(options && options.domainSource || '');
        var scopeType = options && options.scopeType || '';
        var text = options && options.text || '';
        var nodes = options && options.nodes || [];
        var types = options && options.types || {};
        var rootId = options && options.rootId;
        var domainImport = options && options.domainImport || 'Generated.Domain';
        var constraintsImport = options && options.constraintsImport || 'Generated.Constraints';
        var namespace = (domainSource.match(/^namespace\s+(\S+)/m) || [])[1] || 'Domain';
        var parsed;
        // Lean's default recursion depth is too small for hundreds of nodes, or for one with a hundred children.
        // Its work limit is meant for proofs written by hand; a run has a time limit of its own (leanRun).
        // Rules are settled by a plain `decide`, which says "is false" when a rule is broken. What the generator
        // states about its own tables goes to the kernel only, which is faster but does not say why it refuses.
        var modelBody = ['set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', ''];
        var constraintDefs = [];
        var theorems = [];
        var env;
        var monolithic;
        var readers;
        var ordered;
        var descendantsUsed;
        var prelude = [];
        var supports = [];
        var reaches = [];
        var runs = false;
        var below = [];
        var library;
        var libraryImport;
        var general = [];
        var offending = [];
        var theories = [];
        var reads = [];
        var always = [];
        var agreements = [];
        var ruleRuns = 'none';

        if (!scopeType || !types[scopeType]) {
            return fail('Lean has no structure for ' + (scopeType || 'the model') + '.');
        }
        helpers = {};
        fresh = 0;
        try {
            setGuids(nodes, options && options.guids);
            parsed = constraintCheck.parseText(text);
            parsed.constraints = desugar(constraintCheck.expandDefines(parsed));
        } catch (err) {
            return fail(err.message || String(err));
        }
        try {
            var nodesById = {};
            var parentOf = {};
            // A theory with laws is needed only by rules with `always`; one with functions, by the rules that call them.
            theories = applyTheories(parsed, options.theories, types, scopeType).filter(function (theory) {
                return theory.functions || parsed.constraints.some(isAlways);
            });
            theories.forEach(function (theory) {
                reads = reads.concat((theory.reads || []).filter(function (name) { return reads.indexOf(name) === -1; }));
            });
            parsed.constraints = applyRuns(parsed.constraints, theories, types);
            ruleRuns = theories.filter(function (theory) { return theory.runs && theory.runs.start; }).map(function (theory) {
                return '(some (' + leanString(stateOf(theory.runs).name) + ', ' + declLean(runsDecl(theory.runs, types)) + '))';
            })[0] || 'none';
            if (options.constraintsOnly) {
                nodes = readableNodes(nodes, rootId, parsed.constraints, types, reads);
                modelBody.push('-- Only the nodes that the constraints can read. META rules are not checked here.');
                modelBody.push('');
            }
            nodes.forEach(function (node) {
                nodesById[node.id] = node;
                (node.children || []).forEach(function (childId) {
                    parentOf[childId] = node.id;
                });
            });
            ordered = orderNodes(nodes, function (node, kind, name) {
                var owner = declaringType(types, node.metaType, kind, name);
                var member = null;
                (types[owner] && types[owner][kind] || []).forEach(function (item) {
                    if (item.name === name) {
                        member = item;
                    }
                });
                // Not in the META: not emitted, so no order needed.
                return !!member && !holdsIds(types, owner, kind === 'sets' ? member.memberTypes : member.targetTypes);
            });
            modelBody = modelBody.concat(TREE_PRELUDE);
            ordered.forEach(function (node) {
                modelBody.push(emitNode(node, nodesById, types, rootId, parentOf));
                modelBody.push('');
            });
            modelBody.push(emitResolve(nodes, rootId));
            modelBody.push('');
            modelBody.push(emitPointerChecks(ordered, types, rootId));
            modelBody.push('');
            readers = {};
            modelBody.push(emitContained(scopeType, types, nodes, rootId, readers));
            below = belowTypes(parsed.constraints);
            descendantsUsed = descendantTypes(parsed.constraints, types);
            descendantsUsed = descendantsUsed.concat(reads.filter(function (name) {
                return descendantsUsed.indexOf(name) === -1;
            }));
            descendantsUsed = descendantsUsed.concat(below.filter(function (name) {
                return descendantsUsed.indexOf(name) === -1;
            }));
            if (descendantsUsed.length) {
                prelude = DESCENDANTS_PRELUDE.slice();
                modelBody.push(emitDescendants(scopeType, types, ordered, rootId, descendantsUsed));
            }
            supports = supportCalls(parsed.constraints);
            reaches = reachCalls(parsed.constraints, types);
            runs = runsUsed(parsed.constraints);
            if (supports.length || below.length || reaches.length || runs) {
                prelude = prelude.concat(SUPPORT_PRELUDE);
                modelBody.push(emitNumbering(scopeType, ordered, rootId));
                modelBody.push(emitBelow(scopeType, below));
                supports.forEach(function (parts) {
                    constraintDefs = constraintDefs.concat(supportDef(parts, types, scopeType));
                });
            }
            if (runs) {
                prelude = prelude.concat(RUNS_PRELUDE);
            }
            if (reaches.length) {
                prelude = prelude.concat(REACH_PRELUDE);
                reaches.forEach(function (parts) {
                    constraintDefs = constraintDefs.concat(reachDef(parts, scopeType));
                });
            }
            env = {model: 'checked', vars: {}};
            theories.forEach(function (theory) {
                constraintDefs.push(theory.source.trim(), '');
                theorems = theorems.concat(theoryConditions(theory));
            });
            (parsed.constraints || []).forEach(function (constraint) {
                if (constraint.notShown) {
                    var unshown = notShownRule(constraint);
                    always.push(unshown.record);
                    theorems = theorems.concat(unshown.theorems);
                    agreements.push({name: constraint.name, covered: false, reason: 'not shown for this model'});
                    return;
                }
                if (isAlways(constraint)) {
                    var record = alwaysRule(constraint, theories, types, scopeType);
                    always.push(record);
                    constraintDefs = constraintDefs.concat(constraint.definition);
                    theorems = theorems.concat(constraint.theorems, '#print axioms ' + leanIdent(constraint.name + '_holds'), '');
                    agreements.push(readsAgreement(constraint, record, theories, types, scopeType));
                    return;
                }
                if (constraint.body.k === 'runs' && constraint.body.runs.loops === 'dropped') {
                    var left = runsLeftRule(constraint, types, scopeType);
                    always.push(left.record);
                    theorems = theorems.concat(left.theorems);
                }
                var expr = translateProp(constraint.body, env, types, scopeType);
                var binders = containedInstanceBinders(types, scopeType, [constraint]);
                var params = ' (checked : ' + leanIdent(scopeType) + ')' + (binders ? ' ' + binders : '');
                // The constraint is the proposition itself. `decide` proves it for one model, and
                // Lean's kernel checks that proof; no separate executable check has to be trusted.
                constraintDefs.push('def ' + leanIdent(constraint.name) + params + ' : Prop :=');
                constraintDefs.push('  ' + expr);
                constraintDefs.push('');
                constraintDefs.push('instance' + params + ' : Decidable (' +
                    leanIdent(constraint.name) + ' checked) := by');
                constraintDefs.push('  unfold ' + leanIdent(constraint.name) + '; infer_instance');
                constraintDefs.push('');
                theorems.push('theorem ' + leanIdent(constraint.name + '_holds') + ' : ' +
                    leanIdent(constraint.name) + ' checkedModel := by decide');
                offenders(constraint.body, {model: 'checkedModel', vars: {}}, types, scopeType).forEach(function (ids) {
                    offending.push({constraint: constraint.name, ids: ids});
                    theorems.push('#eval IO.println (" ".intercalate (' + leanString(OFFENDING) + ' :: ' +
                        leanString(constraint.name) + ' :: (' + ids + ')))');
                });
                // What the proof rests on: a function of a theory could bring an axiom or `sorry` (axiomsOf).
                theorems.push('#print axioms ' + leanIdent(constraint.name + '_holds'));
                theorems.push('');
                general = general.concat(generalTheorems(constraint, types, scopeType));
                agreements.push(agreement(constraint, types, scopeType, binders));
            });
            // META verdicts come from the META check (emitMetaTables, lean/WebGMELean/Metamodel.lean), not from META
            // rules in the generated Lean.
        } catch (err) {
            return fail(err.message || String(err));
        }

        monolithic = prelude.concat(modelBody, constraintDefs, theorems);
        library = (theories.some(function (theory) { return theory.quantities; }) ? ['Always', 'Network'] : [])
            .concat(supports.length ? ['Argument'] : []).concat(usesOne(parsed.constraints) ? ['Coverage'] : [])
            .concat(reaches.length ? ['Reach'] : []).concat(runs ? ['Runs'] : []).concat(usesText(parsed.constraints) ? ['Text'] : []);
        theories.forEach(function (theory) {
            (theory.library || []).forEach(function (name) {
                if (library.indexOf(name) === -1) {
                    library.push(name);
                }
            });
        });
        libraryImport = library.map(function (name) { return 'import WebGMELean.' + name + '\n'; }).join('');
        return {
            ok: true,
            error: '',
            proved: (parsed.constraints || []).length,
            // Files of the Lean library that the program's theorems rest on.
            library: library.map(function (name) { return 'WebGMELean/' + name + '.lean'; }),
            // How many nodes the program holds; fewer than the model has with constraintsOnly.
            nodeCount: nodes.length,
            // The path of each GUID that Lean may print, for messages.
            paths: pathsOfGuids(),
            namespace: namespace,
            // Types and META rules: changes only with the META.
            domainModule: domainSource.replace(/\s*$/, '') + '\n\nend ' + namespace + '\n',
            // Constraint defs over the domain: changes with the constraint text.
            constraintsModule: libraryImport + 'import ' + domainImport + '\n\n' +
                'namespace ' + namespace + '\n\n' +
                prelude.concat(constraintDefs).join('\n') +
                '\nend ' + namespace + '\n',
            // Instance nodes and the theorems that apply the constraints to this model.
            modelModule: 'import ' + constraintsImport + '\n\n' +
                'namespace ' + namespace + '\n\n' +
                modelBody.concat(theorems).join('\n') +
                '\nend ' + namespace + '\n',
            // Rules with `always`: the theory, and the theorems about the model that each rests on.
            always: always,
            // Per constraint, the Lean terms that list the elements which break it.
            offending: offending,
            // What the constraints amount to for every model. Names no model: changes with the constraint text.
            general: general,
            generalModule: general.length ? 'import WebGMELean.Coverage\nimport WebGMELean.Argument\nimport WebGMELean.Reach\nimport WebGMELean.Runs\nimport ' +
                constraintsImport + '\n\nnamespace ' + namespace + '\n\n' +
                general.map(function (item) { return item.source; }).join('\n\n') + '\n\n' +
                general.map(function (item) { return '#print axioms ' + item.name; }).join('\n') +
                '\n\nend ' + namespace + '\n' : '',
            // The translation check (Task 2): per rule, whether its generated Lean is proved to say what the rule means
            // (`covered`, with the theorem's name), or why that is not checked.
            agreements: agreements.map(function (item) {
                return {name: item.name, covered: item.covered, theorem: item.theorem || null, reason: item.reason || null,
                    reads: item.reads ? {theorem: item.reads.theorem} : null};
            }),
            // Task 3: the raw model, and per covered rule what meaningModule needs.
            meaning: agreements.some(function (item) { return item.covered || item.reads; }) ? {
                raw: emitRaw(nodes, types),
                depth: descendantsUsed && descendantsUsed.length ? '_depth' : '0',
                text: textHeader(text, ruleRuns).join('\n'),
                rules: agreements.filter(function (item) { return item.covered; }).map(function (item) {
                    return {name: item.name, source: item.source, checks: item.checks, inv: item.inv};
                }),
                reads: agreements.filter(function (item) { return item.reads; }).map(function (item) {
                    return {name: item.name, theorem: item.reads.theorem, source: item.reads.source, checks: item.reads.checks};
                })
            } : null,
            // What the META rules mean: the raw model, the META as data, and per node its META theorems. Null with
            // constraintsOnly, which states no META rule.
            meta: !options.constraintsOnly && options.meta ? Object.assign(emitMetaTables(options.meta, nodes), {rootId: rootId}) : null,
            agreeModule: agreements.some(function (item) { return item.covered; }) ? 'import WebGMELean.RulesAgree\nimport WebGMELean.Parse\n' +
                'import ' + constraintsImport + '\n\nnamespace ' + namespace + '\n\n' + AGREE_PRELUDE.join('\n') + '\n' +
                textHeader(text, ruleRuns).join('\n') + '\n' +
                agreements.filter(function (item) { return item.covered; }).map(function (item) { return item.source; }).join('\n') +
                '\n' + agreements.filter(function (item) { return item.covered; }).map(function (item) {
                    return '#print axioms ' + leanIdent(item.theorem) + '\n#print axioms ' + leanIdent(item.name + '_parsed');
                }).join('\n') + '\n\nend ' + namespace + '\n' : '',
            // Single-file form kept for artifacts and tests that do not use Lake modules.
            source: libraryImport + domainSource.replace(/\s*$/, '') + '\n\n' +
                monolithic.join('\n') + '\nend ' + namespace + '\n'
        };
    }

    /**
     * The META as generateDomainDSL expects it. Concepts, bases, mixins and targets are named
     * by their key (docs/naming.md), so concepts that share a name stay apart.
     */
    function metamodelNodes(language) {
        var concepts = language && language.concepts || {};
        var nodes = [];
        Object.keys(concepts).forEach(function (metaPath) {
            var concept = concepts[metaPath];
            var base = concept.base ? concepts[concept.base] : null;
            if (!concept.name || concept.name === 'META') {
                return;
            }
            nodes.push({
                name: concept.key,
                isAbstract: concept.isAbstract === true,
                baseType: base ? base.key : null,
                mixins: (concept.mixins || []).map(function (mixin) {
                    return mixin.key;
                }).filter(Boolean),
                childMin: concept.children ? concept.children.min : null,
                childMax: concept.children ? concept.children.max : null,
                attributes: Object.keys(concept.attributes || {}).filter(function (name) {
                    return concept.attributes[name] && concept.attributes[name].own;
                }).map(function (name) {
                    return {name: name, type: concept.attributes[name].type || 'string'};
                }),
                pointers: Object.keys(concept.pointers || {}).filter(function (name) {
                    return concept.pointers[name] && concept.pointers[name].own;
                }).map(function (name) {
                    var pointer = concept.pointers[name];
                    return {
                        name: name,
                        targetTypes: (pointer.targets || []).map(function (target) { return target.key; }).filter(Boolean),
                        min: pointer.min || 0,
                        max: pointer.max === undefined ? 1 : pointer.max
                    };
                }),
                sets: Object.keys(concept.sets || {}).filter(function (name) {
                    return concept.sets[name] && concept.sets[name].own;
                }).map(function (name) {
                    var set = concept.sets[name];
                    return {
                        name: name,
                        memberTypes: (set.targets || []).map(function (target) { return target.key; }).filter(Boolean),
                        min: set.min || 0,
                        max: set.max === undefined ? null : set.max,
                        members: (set.targets || []).filter(function (target) {
                            return !!target.key;
                        }).map(function (target) {
                            return {
                                memberType: target.key,
                                min: target.min || 0,
                                max: target.max === undefined ? null : target.max
                            };
                        })
                    };
                }),
                containments: ((concept.children && concept.children.targets) || []).filter(function (target) {
                    return !!target.key;
                }).map(function (target) {
                    return {
                        childType: target.key,
                        min: target.min || 0,
                        max: target.max === undefined ? null : target.max
                    };
                })
            });
        });
        return nodes;
    }

    function constraintSections(text) {
        var sections = [];
        var current = null;
        String(text || '').split(/\r?\n/).forEach(function (line) {
            var match = /^\s*constraint\s+([A-Za-z_]\w*)/.exec(line);
            if (match) {
                current = {name: match[1], lines: []};
                sections.push(current);
                return;
            }
            if (!current || !line.trim() || /^\s*\/\//.test(line) || /^\s*constraintset\b/.test(line)) {
                return;
            }
            if (/^\s*(constraint|define|uses)\b/.test(line)) {
                current = null;
                return;
            }
            current.lines.push(line.trim());
        });
        return sections;
    }

    function declarations(source) {
        var items = [];
        String(source || '').split(/\r?\n/).forEach(function (line, index) {
            var match = new RegExp('^(theorem|def)\\s+(' + LEAN_NAME + ')').exec(line);
            if (match) {
                // Names are kept as written in WebGME, without Lean's quotes.
                items.push({kind: match[1], name: unquote(match[2]), line: index + 1});
            }
        });
        return items;
    }

    // The element ids printed for a constraint (see offenders), as nodes.
    // Lean prints the GUIDs of the elements that break a rule; the nodes say whose they are.
    // Where a node sits under the checked element, by the names a user sees ("Goals / G1"), and its parent's
    // path, to open the parent in the editor with the node selected. Paths are for links, not for reading.
    // A name that siblings share gets the start of the GUID: "Goal (a22708f8)".
    function placeFinder(nodes, rootId) {
        var byId = {};
        var parent = {};
        (nodes || []).forEach(function (node) {
            byId[node.id] = node;
            (node.children || []).forEach(function (child) {
                parent[child] = node.id;
            });
        });
        function label(node) {
            var name = node.name || '(unnamed ' + (node.metaType || 'element') + ')';
            var siblings = parent[node.id] && byId[parent[node.id]] ? byId[parent[node.id]].children : [];
            var same = siblings.filter(function (sibling) { return byId[sibling] && byId[sibling].name === node.name; });
            return same.length > 1 && node.guid ? name + ' (' + node.guid.slice(0, 8) + ')' : name;
        }
        return function (id) {
            var names = [];
            for (var at = id; at && at !== rootId && byId[at]; at = parent[at]) {
                names.unshift(label(byId[at]));
            }
            return {place: names.join(' / '), parent: parent[id] || ''};
        };
    }

    function offendingNodes(logText, constraintName, nodes, rootId) {
        var ids = {};
        String(logText || '').split(/\r?\n/).forEach(function (line) {
            var words = line.trim().split(' ');
            if (words[0] === OFFENDING && words[1] === constraintName) {
                words.slice(2).forEach(function (id) {
                    ids[id.replace(/-/g, '').toLowerCase()] = true;
                });
            }
        });
        var placeOf = placeFinder(nodes, rootId);
        return (nodes || []).filter(function (node) {
            return node.guid && ids[guidHex(node.guid)];
        }).map(function (node) {
            var at = placeOf(node.id);
            return {id: node.id, guid: node.guid, name: node.name || '', place: at.place, parent: at.parent};
        });
    }

    function offendingText(found) {
        if (!found.length) {
            return '';
        }
        return '. Broken by: ' + found.slice(0, OFFENDING_SHOWN).map(function (node) {
            return node.place || node.name || 'unnamed';
        }).join(', ') + (found.length > OFFENDING_SHOWN
            ? ' and ' + (found.length - OFFENDING_SHOWN) + ' more' : '') + '.';
    }

    // The axioms of Lean itself. A proof that needs another one, or `sorryAx`, proves nothing about the model.
    var STANDARD_AXIOMS = {propext: true, 'Classical.choice': true, 'Quot.sound': true};

    /**
     * What `#print axioms` said a theorem rests on beyond Lean's own axioms: a list, empty when nothing; null when it said nothing
     * about the theorem.
     */
    // A theorem whose statement Lean could not read is still added, and `#print axioms` then names no axiom. Lean reports
    // in the order of the file, so an error after the answer for the theorem before and ahead of this one belongs to it.
    var AXIOMS_ANSWER = /'[^'\s]+' (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])/g;

    function axiomsOf(logText, name) {
        var log = String(logText || '').replace(/\r?\n\s*/g, ' ');
        var names = [name, leanIdent(name)].map(function (item) { return item.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); });
        var match = new RegExp('\'(?:[^\'\\s]*\\.)?(?:' + names.join('|') + ')\' (does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])').exec(log);
        var from = 0;
        var answer;
        if (!match) {
            return null;
        }
        AXIOMS_ANSWER.lastIndex = 0;
        while ((answer = AXIOMS_ANSWER.exec(log)) && answer.index < match.index) {
            from = answer.index + answer[0].length;
        }
        if (/:\d+:\d+: error/.test(log.slice(from, match.index))) {
            return null;
        }
        return (match[2] || '').split(',').map(function (item) { return item.trim(); }).filter(function (item) {
            return item && !STANDARD_AXIOMS[item];
        });
    }

    function axiomsText(extra) {
        return 'The proof rests on ' + extra.join(', ') + ', which Lean takes on trust. No verdict.';
    }

    // Lean names some of its errors: "error(lean.invalidField): ...". Its hints are about Lean, not the rule.
    function leanErrors(logText) {
        var errors = [];
        var current = null;
        String(logText || '').split(/\r?\n/).forEach(function (line) {
            var match = /^.*:(\d+):\d+:\s*error(?:\([^)]*\))?:\s*(.*)$/.exec(line);
            if (match) {
                current = {line: Number(match[1]), message: match[2], lines: [match[2]]};
                errors.push(current);
                return;
            }
            if (/^.*:\d+:\d+:\s*(?:warning|info)\b/.test(line) || /^'[^']*' (?:does not depend on any axioms|depends on axioms)/.test(line)) {
                current = null;
                return;
            }
            if (current && line.trim() && line.indexOf(OFFENDING + ' ') !== 0 && !/^Hint: /.test(line)) {
                current.lines.push(line);
            }
        });
        return errors;
    }

    function splitOwner(rest, concepts) {
        var best = '';
        (concepts || []).forEach(function (name) {
            var ident = name;
            if ((rest === ident || rest.indexOf(ident + '_') === 0) && ident.length > best.length) {
                best = ident;
            }
        });
        if (!best) {
            return {owner: rest, tail: ''};
        }
        return {owner: best, tail: rest.slice(best.length).replace(/^_/, '')};
    }

    function metaDetail(rule, nodeLabel, concepts) {
        var tail;
        var split;
        var parts;
        if (/_child_type$/.test(rule)) {
            return nodeLabel + ' has a child whose type is not allowed.';
        }
        if (/_target$/.test(rule)) {
            split = splitOwner(rule.replace(/^_/, '').replace(/_target$/, ''), concepts);
            return nodeLabel + ' has its ' + (split.tail || 'pointer') + ' pointing to an element of a type the META does not allow.';
        }
        if (/_child_cardinality$/.test(rule)) {
            tail = rule.replace(/^_/, '').replace(/_child_cardinality$/, '');
            split = splitOwner(tail, concepts);
            if (split.tail) {
                return nodeLabel + ' does not have the required number of ' + split.tail + ' children.';
            }
            return nodeLabel + ' does not have the required number of children.';
        }
        if (/_member_cardinality$/.test(rule)) {
            tail = rule.replace(/^_/, '').replace(/_member_cardinality$/, '');
            split = splitOwner(tail, concepts);
            parts = split.tail ? split.tail.split('_') : [];
            if (parts.length >= 2) {
                return nodeLabel + ' does not have the required number of ' +
                    parts.slice(1).join(' ') + ' members in ' + parts[0] + '.';
            }
            if (parts.length === 1) {
                return nodeLabel + ' does not have the required number of members in ' + parts[0] + '.';
            }
            return nodeLabel + ' does not have the required number of set members.';
        }
        return rule + ' does not hold for ' + nodeLabel + '.';
    }

    /**
     * Whether Lean stopped before it could tell if a theorem holds. `decide` says "is false" when it
     * has settled that a constraint does not hold; any other error on a constraint settles nothing.
     */
    function undecided(error, isConstraint) {
        var text = error.lines.join('\n');
        return isConstraint ? !/\bis false\b/.test(text) :
            /maximum recursion depth|\(deterministic\) timeout|maximum number of heartbeats|stack overflow/i.test(text);
    }

    function undecidedText(name, error) {
        return 'Lean could not settle ' + name + ', so this is not a verdict on the model. Lean says: ' +
            error.lines.slice(0, 2).join(' ');
    }

    function diagnoseRun(options) {
        var source = options && options.source || '';
        var text = options && options.text || '';
        var nodes = options && options.nodes || [];
        var rootId = options && options.rootId;
        var passed = !!(options && options.ok);
        var decls = declarations(source);
        var sections = constraintSections(text);
        var byName = {};
        var concepts = {};
        var failures = [];
        var seen = {};
        var firstErrorLine = null;
        nodes.forEach(function (node) {
            byName[nodeTerm(node, rootId)] = node;
            if (node.metaType) {
                concepts[node.metaType] = true;
            }
        });
        concepts.FCO = true;
        function nodeLabel(term) {
            var node = byName[term];
            if (node && node.name) {
                return node.name;
            }
            if (term === 'checkedModel') {
                return 'the model';
            }
            return term;
        }
        function conditionText(stem) {
            var found = '';
            (options.always || []).forEach(function (rule) {
                rule.needs.forEach(function (need) {
                    if (need.theorem === stem + '_holds') {
                        found = (found ? found.split('. ')[0] + ', ' : 'Not shown: ') + rule.constraint + '. ' + need.text;
                    }
                });
            });
            return found;
        }
        function describeTheorem(theorem) {
            var stem = theorem.endsWith('_holds') ? theorem.slice(0, -'_holds'.length) : theorem;
            var section = null;
            var rule = stem;
            var term = 'checkedModel';
            var bestLen = 0;
            sections.forEach(function (item) {
                if (item.name === stem) {
                    section = item;
                }
            });
            if (generatorCheck(stem)) {
                return {kind: 'program', name: stem, body: '', detail: generatorCheck(stem)};
            }
            if (aboutBehavior(stem)) {
                return {kind: 'condition', name: stem, body: '', detail: conditionText(stem)};
            }
            if (section) {
                return {
                    kind: 'constraint',
                    name: section.name,
                    body: section.lines.join(' '),
                    detail: section.name + ' does not hold.' +
                        (section.lines.length ? ' ' + section.lines.join(' ') : '') +
                        offendingText(offendingNodes(options && options.log, section.name, nodes, rootId))
                };
            }
            Object.keys(byName).forEach(function (candidate) {
                if (candidate !== 'checkedModel' && stem.endsWith('_' + candidate) &&
                        candidate.length > bestLen) {
                    bestLen = candidate.length;
                    rule = stem.slice(0, -(candidate.length + 1));
                    term = candidate;
                }
            });
            if (rule.charAt(0) === '_') {
                return {
                    kind: 'meta',
                    name: rule,
                    body: '',
                    detail: metaDetail(rule, nodeLabel(term), Object.keys(concepts))
                };
            }
            return null;
        }
        if (!passed) {
            leanErrors(options && options.log).forEach(function (error) {
                var nearest = null;
                var described;
                var limit;
                decls.forEach(function (decl) {
                    if (decl.line <= error.line) {
                        nearest = decl;
                    }
                });
                if (firstErrorLine === null || error.line < firstErrorLine) {
                    firstErrorLine = error.line;
                }
                if (!nearest || seen[nearest.name]) {
                    return;
                }
                seen[nearest.name] = true;
                limit = MEMORY_LIMIT.exec(error.lines.join('\n'));
                if (limit) {
                    // Not a mistake of the model or of the generator: Lean stopped at a limit.
                    failures.push({kind: 'program', name: nearest.name, body: '',
                        detail: 'Lean stopped at a limit (' + limit[0] + ') while checking ' +
                            nearest.name.replace(/_holds$/, '') + ', so there is no verdict. The model may need more ' +
                            'than the server allows (config.plugin.CheckWithLean.memoryMB).'});
                    return;
                }
                described = nearest.kind === 'theorem' ? describeTheorem(nearest.name) : null;
                if (!described) {
                    failures.push({
                        kind: 'program',
                        name: nearest.name,
                        body: '',
                        detail: 'The generated check failed. ' + error.lines.slice(0, 4).join(' ')
                    });
                    return;
                }
                if (described.kind !== 'program' && undecided(error, described.kind === 'constraint')) {
                    described = {kind: 'program', name: described.name, body: described.body,
                        detail: undecidedText(described.name, error)};
                }
                failures.push(described);
            });
            if (!failures.length) {
                failures.push({
                    kind: 'program',
                    name: '',
                    body: '',
                    detail: 'The check failed before a constraint could be named.'
                });
            }
        }
        return {
            ok: passed,
            failures: failures,
            proved: sections.filter(function (section) {
                var theorem = section.name + '_holds';
                var decl = null;
                decls.forEach(function (item) {
                    if (item.kind === 'theorem' && item.name === theorem) {
                        decl = item;
                    }
                });
                if (!decl) {
                    return false;
                }
                if (passed) {
                    return true;
                }
                return firstErrorLine !== null && decl.line < firstErrorLine && !seen[theorem];
            }).map(function (section) { return section.name; }),
            metaChecked: decls.filter(function (decl) {
                return decl.kind === 'theorem' && decl.name.charAt(0) === '_' &&
                    !generatorCheck(decl.name) && !aboutBehavior(decl.name);
            }).length,
            unchecked: sections.filter(function (section) {
                var theorem = section.name + '_holds';
                var decl = null;
                decls.forEach(function (item) {
                    if (item.kind === 'theorem' && item.name === theorem) {
                        decl = item;
                    }
                });
                // Lean goes on after an error, so a theorem it reported on was checked, not skipped.
                return decl && !passed && firstErrorLine !== null && decl.line > firstErrorLine && !seen[theorem];
            }).map(function (section) { return section.name; })
        };
    }

    /**
     * The result of every theorem in a checked model module, for the evidence record.
     *
     * Lean elaborates each theorem on its own, so a theorem without an error was proved. That stops
     * being true when a definition is broken (later theorems may then rest on it), or when Lean did
     * not finish; nothing is reported as proved in those cases.
     *
     * @param {object} options - source (model module), log, text, nodes, rootId, and finished:
     *   true when Lean ran on the model module to the end.
     */
    function aboutBehavior(stem) {
        return stem.indexOf(THEORY) === 0 || stem.indexOf(ENOUGH) === 0;
    }

    /**
     * A rule with `always` is shown when Lean accepts it and everything it rests on: Lean takes a theorem that uses a refused one
     * without a word. When a condition fails, the rule is not broken. It is not shown, since the theory says nothing then.
     */
    function noteAlways(options, theorems) {
        var byName = {};
        theorems.forEach(function (theorem) { byName[theorem.name] = theorem; });
        (options.always || []).forEach(function (rule) {
            var theorem = byName[rule.constraint + '_holds'];
            var missing = rule.needs.filter(function (need) { return !byName[need.theorem] || byName[need.theorem].status !== 'proved'; });
            var refuted = missing.filter(function (need) { return byName[need.theorem] && byName[need.theorem].status === 'failed'; });
            if (!theorem) {
                return;
            }
            theorem.always = {theory: rule.theory, about: rule.about};
            if (!missing.length) {
                return;
            }
            theorem.status = refuted.length && theorem.status !== 'unknown' ? 'not-shown' : 'unknown';
            theorem.message = refuted.map(function (need) { return need.text; }).join(' ') || 'Lean did not settle what the rule rests on.';
            theorem.unshownAt = refuted.some(function (need) { return need.where; }) ?
                offendingNodes(options.log, rule.constraint, options.nodes, options.rootId) : [];
        });
    }

    function theoremResults(options) {
        var decls = declarations(options.source);
        var sections = constraintSections(options.text);
        var byTerm = {};
        var concepts = {FCO: true};
        var errors = {};
        var open = {};
        // Lean can be set to stop after a number of errors. What comes after was then not checked.
        var broken = options.finished && !/maximum number of errors \(/.test(options.log || '') ? '' :
            'Lean did not finish checking the model.';
        var theorems;
        var placeOf = placeFinder(options.nodes, options.rootId);
        (options.nodes || []).forEach(function (node) {
            byTerm[nodeTerm(node, options.rootId)] = node;
            if (node.metaType) {
                concepts[node.metaType] = true;
            }
        });
        // Lean stopped at one of its limits (the server's memory limit, recursion depth, its own step count): what it
        // was proving is not decided either way, and the error says nothing about the model or the generator.
        var exhausted = '';
        leanErrors(options.log).forEach(function (error) {
            var nearest = null;
            var limit = MEMORY_LIMIT.exec(error.lines.join('\n'));
            decls.forEach(function (decl) {
                if (decl.line <= error.line) {
                    nearest = decl;
                }
            });
            if (limit) {
                exhausted = exhausted || 'Lean stopped at a limit (' + limit[0] + ')' +
                    (nearest ? ' while checking ' + nearest.name.replace(/_holds$/, '') : '') +
                    ', so there is no verdict. The model may need more than the server allows ' +
                    '(config.plugin.CheckWithLean.memoryMB).';
            }
            if (!nearest || nearest.kind !== 'theorem') {
                broken = broken || (limit ? '' : 'The generated program is broken: ' + error.message);
                return;
            }
            if (errors[nearest.name]) {
                return;
            }
            errors[nearest.name] = error.lines.slice(0, 6).join('\n');
            open[nearest.name] = limit ? exhausted : undecided(error, sections.some(function (item) {
                return item.name + '_holds' === nearest.name;
            })) && undecidedText(nearest.name.replace(/_holds$/, ''), error);
        });
        if (exhausted) {
            broken = exhausted;
        }
        if (options.finished && options.exitCode !== 0 && !broken && !Object.keys(errors).length) {
            broken = 'Lean failed without naming a theorem.';
        }
        // Only a rule settled by `decide`: one with `always` is built from other theorems, and one of those that Lean did not take
        // is already "not shown".
        var sourceLines = String(options.source || '').split(/\r?\n/);
        decls.forEach(function (decl) {
            var extra = decl.kind === 'theorem' && !errors[decl.name] && /_holds$/.test(decl.name) &&
                / := by decide$/.test(sourceLines[decl.line - 1] || '') && axiomsOf(options.log, decl.name);
            if (extra && extra.length) {
                open[decl.name] = axiomsText(extra);
            }
        });
        theorems = decls.filter(function (decl) {
            return decl.kind === 'theorem';
        }).map(function (decl) {
            var stem = decl.name.replace(/_holds$/, '');
            var section = sections.filter(function (item) {
                return item.name === stem;
            })[0];
            var result = {
                name: decl.name,
                status: broken || open[decl.name] ? 'unknown' : errors[decl.name] ? 'failed' : 'proved'
            };
            var term = '';
            if (errors[decl.name]) {
                result.message = errors[decl.name];
            } else if (open[decl.name]) {
                result.message = open[decl.name];
            }
            if (generatorCheck(stem)) {
                result.kind = 'generator';
                return result;
            }
            if (aboutBehavior(stem)) {
                result.kind = 'condition';
                return result;
            }
            if (section) {
                result.kind = 'constraint';
                result.statement = section.lines.join(' ');
                if (result.status === 'failed') {
                    result.brokenBy = offendingNodes(options.log, section.name, options.nodes, options.rootId);
                }
                return result;
            }
            result.kind = 'meta';
            Object.keys(byTerm).forEach(function (candidate) {
                if (stem.endsWith('_' + candidate) && candidate.length > term.length) {
                    term = candidate;
                }
            });
            result.node = term ? byTerm[term].id : options.rootId;
            result.place = placeOf(result.node).place;
            if (result.status === 'failed') {
                result.statement = metaDetail(term ? stem.slice(0, -(term.length + 1)) : stem,
                    (term && byTerm[term].name) || 'The model', Object.keys(concepts));
            }
            return result;
        });
        noteAlways(options, theorems);
        // A failed self-check of the generator means the Lean files do not say what WebGME holds: no verdict.
        theorems.forEach(function (item) {
            if (!broken && item.kind === 'generator' && item.status === 'failed') {
                broken = 'Lean refused ' + item.name + '. ' + generatorCheck(item.name);
            }
        });
        // With nothing shown to fail and something left open, there is no verdict.
        if (!broken && !theorems.some(function (item) { return item.status === 'failed'; })) {
            broken = Object.keys(open).map(function (name) { return open[name]; }).filter(Boolean)[0] ||
                theorems.filter(function (item) { return item.status === 'not-shown'; }).map(function (item) {
                    return 'Not shown: ' + item.name.replace(/_holds$/, '') + '. ' + item.message;
                })[0] || '';
        }
        return {
            status: broken ? 'error' : Object.keys(errors).length ? 'failed' : 'passed',
            error: broken,
            theorems: theorems
        };
    }

    /**
     * The model module once more, after a check that found something broken, now with every verdict as a theorem
     * that Lean accepts: `X_holds`, or `X_broken` for its negation. `X_broken_at` states which elements break the
     * rule: exactly these, or for `supported`, that support breaks off at these and that every element asked about is
     * supported, is one of these, or rests on one. Empty when the check gave no verdict or found nothing broken; Check.lean then says it all.
     *
     * @param {object} program - from buildProgram
     * @param {object} results - from theoremResults
     * @param {string} log - what Lean printed in that check
     * @param {string} [source] - the single-file form, program.source; else the model module
     */
    function verdictModule(program, results, log, source) {
        var status = {};
        var lists = {};
        if (results.status !== 'failed') {
            return '';
        }
        results.theorems.forEach(function (theorem) {
            status[theorem.name] = theorem.status;
        });
        String(log || '').split(/\r?\n/).forEach(function (line) {
            var words = line.trim().split(' ');
            if (words[0] === OFFENDING) {
                (lists[words[1]] = lists[words[1]] || []).push(words.slice(2).filter(Boolean));
            }
        });
        function elements(name) {
            return program.offending.filter(function (item) {
                return item.constraint === name;
            }).map(function (item, i) {
                var ids = (lists[name] || [])[i] || [];
                var support = SUPPORT_FAULTS.exec(item.ids);
                // Lean printed GUIDs; the comment gives the path in this version of the project.
                var list = '[\n' + ids.map(function (id, at) {
                    return '      ⟨0x' + guidHex(id) + '⟩' + (at < ids.length - 1 ? ',' : '') + '  -- ' +
                        ((program.paths || {})[guidText(id)] || id || '/');
                }).join('\n') + '\n    ]';
                var theorem = '\ntheorem ' + leanIdent(name + '_broken_at' + (i ? '_' + (i + 1) : '')) + ' :\n    ';
                if (!ids.length) {
                    return '';
                }
                if (support) {
                    list = '(' + list + '.map ' + support[2].replace('_Numbered.missing', '_numberOf') + ')';
                    return '\n/-- Support breaks off at each of these elements, and every element asked about is supported, is one of these, or rests on one. -/' +
                        theorem + '(∀ c ∈ ' + list + ', ' + support[1] + '.BreaksAt ' + support[2] + ' c) ∧\n    ∀ x ∈ ' + support[3] +
                        ', ' + support[1] + '.Supported x ∨\n      ∃ c ∈ ' + list + ', x = c ∨ ' + support[1] + '.Reaches x c :=\n' +
                        '  WebGMELean.Argument.breaks_exactly_at (by decide +kernel)';
                }
                return '\n/-- Exactly these elements break ' + name + '. -/' + theorem +
                    wrapped(item.ids.replace(/\._id\.guid/g, '._id')) + ' = ' + list + ' := by decide +kernel';
            }).join('');
        }
        return (source || program.modelModule).split('\n').map(function (line) {
            var match = new RegExp('^theorem (' + LEAN_NAME + ') : (.*) := by decide$').exec(line);
            var name = match && match[1].replace(/^«|»$/g, '');
            var stem = match && name.replace(/_holds$/, '');
            var behavior = new RegExp('^theorem (' + LEAN_NAME + ') : ').exec(line);
            if (line.indexOf('#eval IO.println (" ".intercalate (' + leanString(OFFENDING)) === 0) {
                return null;
            }
            var printed = new RegExp('^#print axioms (' + LEAN_NAME + ')$').exec(line);
            if (printed) {
                // Kept for a verdict that stands; a broken rule's theorems say it after their own proofs.
                return status[unquote(printed[1])] === 'proved' ? line : null;
            }
            behavior = behavior && unquote(behavior[1]);
            if (behavior && status[behavior] !== 'proved' && (aboutBehavior(behavior) || (program.always || []).some(function (rule) {
                return rule.constraint + '_holds' === behavior;
            }))) {
                return '-- Not shown: ' + behavior.replace(/_holds$/, '') + '.';
            }
            if (!match || generatorCheck(stem)) {
                return line;
            }
            if (status[name] === 'proved') {
                return line;
            }
            if (status[name] !== 'failed') {
                return '-- No verdict on ' + stem + '.';
            }
            // The kernel alone needs half the time on a large rule, and more on the many small rules of the META.
            return 'theorem ' + leanIdent(stem + '_broken') + ' : ¬ (' + match[2] + ') := by decide' +
                (stem.charAt(0) === '_' ? '' : ' +kernel' + elements(stem) + '\n#print axioms ' + leanIdent(stem + '_broken'));
        }).filter(function (line) {
            return line !== null;
        }).join('\n');
    }

    /**
     * Notes on every broken rule which theorems of the verdict module Lean accepted: refutedBy for the rule's
     * negation, locatedBy for the lists of elements. Returns what went wrong, or an empty text.
     *
     * @param {object} options - results (of theoremResults), source (verdict module), log, finished
     */
    function noteProofs(options) {
        var decls = declarations(options.source);
        var refused = {};
        var accepted = {};
        var missing = [];
        leanErrors(options.log).forEach(function (error) {
            var nearest = null;
            decls.forEach(function (decl) {
                if (decl.line <= error.line) {
                    nearest = decl;
                }
            });
            refused[nearest ? nearest.name : ''] = true;
            // An error outside a theorem leaves nothing to rely on.
            options.finished = options.finished && !!nearest && nearest.kind === 'theorem';
        });
        decls.forEach(function (decl) {
            var extra = axiomsOf(options.log, decl.name);
            accepted[decl.name] = options.finished && decl.kind === 'theorem' && !refused[decl.name] && !(extra && extra.length);
        });
        options.results.theorems.forEach(function (theorem) {
            var name = theorem.name.replace(/_holds$/, '') + '_broken';
            if (theorem.status !== 'failed') {
                return;
            }
            if (accepted[name]) {
                theorem.refutedBy = name;
            } else {
                missing.push(name);
            }
            theorem.locatedBy = Object.keys(accepted).filter(function (other) {
                return accepted[other] && other.indexOf(name + '_at') === 0;
            });
            Object.keys(accepted).forEach(function (other) {
                if (!accepted[other] && other.indexOf(name + '_at') === 0) {
                    missing.push(other);
                }
            });
        });
        return !missing.length ? '' : options.finished ? 'Lean did not accept ' + missing.join(', ') + '.' :
            'Lean did not finish the proofs that the broken rules are broken. The verdicts stand.';
    }

    /**
     * Which of the theorems for every model Lean proved. Each is followed by `#print axioms`, which
     * answers only for a theorem that exists and names `sorryAx` when its proof was not accepted.
     */
    function generalResults(program, log) {
        return (program.general || []).map(function (item) {
            var said = String(log || '').split('\n').filter(function (line) {
                return line.indexOf('\'' + program.namespace + '.' + item.name + '\' ') !== -1;
            }).join(' ');
            return {
                constraint: item.constraint,
                name: item.name,
                meaning: item.meaning,
                status: said && said.indexOf('sorryAx') === -1 ? 'proved' : 'unknown'
            };
        });
    }

    /**
     * The translation check, per rule (research/translation-check/plan.md, Task 2): 'proved' when Lean accepted
     * `X_agrees` on its standard axioms, 'failed' when it did not, 'not covered' when the rule uses a form the
     * check does not cover yet (with the reason).
     */
    function agreeResults(program, log) {
        return (program.agreements || []).map(function (item) {
            var extra;
            if (!item.covered) {
                return {constraint: item.name, status: 'not covered', reason: item.reason};
            }
            // Lean breaks a long list of axioms over several lines.
            extra = axiomsOf(log, item.theorem);
            if (!extra || extra.length) {
                return {constraint: item.name, status: 'failed', theorem: item.theorem, reason: 'Lean did not accept ' + item.theorem + '.'};
            }
            // Task 5: Lean reads the same rule from the text.
            extra = axiomsOf(log, item.name + '_parsed');
            return extra && !extra.length ?
                {constraint: item.name, status: 'proved', theorem: item.theorem, parsed: item.name + '_parsed'} :
                {constraint: item.name, status: 'failed', theorem: item.theorem, reason: 'Lean reads another rule from the text than ' +
                    item.name + '_rule (' + item.name + '_parsed).'};
        });
    }

    /**
     * Which rules of a set are not valid, and why, when the set could not be checked: tried one by one
     * when the program could not be built, or read from Lean's errors when it did not compile.
     *
     * @param {object} options - as for buildProgram
     * @param {object} [program] - the program that was built
     * @param {string} [log] - Lean's output from building Generated/Constraints.lean
     * @returns {object} rule name to message; empty when no single rule is at fault
     */
    function invalidRules(options, program, log) {
        var errors = {};
        var header = (/^\s*constraintset\b.*$/m.exec(options.text || '') || [''])[0];
        header = [header].concat((options.text || '').match(/^[ \t]*uses[ \t]+\w+[ \t]*\r?$/gm) || []).join('\n');
        var decls;
        if (!program || !program.ok) {
            constraintSections(options.text).forEach(function (rule) {
                var alone = buildProgram(Object.assign({}, options, {
                    text: header + '\nconstraint ' + rule.name + ' [error]\n' + rule.lines.join('\n'),
                    nodes: (options.nodes || []).filter(function (node) {
                        return node.id === options.rootId;
                    }).map(function (node) { return Object.assign({}, node, {children: []}); }),
                    constraintsOnly: true
                }));
                if (!alone.ok) {
                    errors[rule.name] = alone.error;
                }
            });
            return errors;
        }
        decls = declarations(program.constraintsModule);
        // Lake writes "error: <file>:<line>:<column>: <message>", Lean "<file>:<line>:<column>: error: <message>".
        leanErrors(String(log || '').replace(/^error: (.*Constraints\.lean:\d+:\d+:) /gm, '$1 error: '))
            .forEach(function (error) {
                var nearest = null;
                decls.forEach(function (decl) {
                    if (decl.line <= error.line) {
                        nearest = decl;
                    }
                });
                if (nearest && !errors[nearest.name] && constraintSections(options.text).some(function (rule) {
                    return rule.name === nearest.name;
                })) {
                    errors[nearest.name] = refusal(error);
                }
            });
        return errors;
    }

    // Lean's error about a rule, with the usual cause said in the terms of the rule.
    function refusal(error) {
        var text = error.lines.slice(0, 6).join(' ').slice(0, 400);
        if (/type mismatch|failed to synthesize/i.test(text) && /\b(String|Int|Nat|Bool|Float)\b/.test(text)) {
            return 'Lean refuses this rule: it compares or uses a value of the wrong kind (text, number, true/false). ' +
                'Text values are written in quotes. Lean says: ' + text;
        }
        return 'Lean refuses this rule: ' + text;
    }

    /**
     * Why Lean refuses a rule, from compiling it without a model. An error inside a theorem for every model
     * is the generator's, not the rule's, and is left out.
     */
    function ruleErrors(source, log, general) {
        var decls = declarations(source);
        var theorems = (general || []).map(function (item) { return item.name; });
        return leanErrors(log).filter(function (error) {
            var nearest = null;
            decls.forEach(function (decl) {
                if (decl.line <= error.line) {
                    nearest = decl;
                }
            });
            return !nearest || theorems.indexOf(nearest.name) === -1;
        }).slice(0, 1).map(refusal);
    }

    return {
        ruleErrors: ruleErrors,
        invalidRules: invalidRules,
        constraintSections: constraintSections,
        generalResults: generalResults,
        stoppedAtLimit: stoppedAtLimit,
        agreeResults: agreeResults,
        meaningModule: meaningModule,
        meaningResults: meaningResults,
        metaModules: metaModules,
        metaLanguageModule: metaLanguageModule,
        readMetaEval: readMetaEval,
        metaTheoremModule: metaTheoremModule,
        metaResults: metaResults,
        theoremResults: theoremResults,
        verdictModule: verdictModule,
        noteProofs: noteProofs,
        buildProgram: buildProgram,
        givenDiffers: givenDiffers,
        metamodelNodes: metamodelNodes,
        diagnoseRun: diagnoseRun
    };
}));
