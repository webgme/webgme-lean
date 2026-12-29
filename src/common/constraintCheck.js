'use strict';

/**
 * Parses constraint-dialect text and reads the scope stored with it.
 * Whether a model satisfies the constraints is checked by Lean.
 */

var KEYWORDS = {
    constraintset: true,
    constraint: true,
    for: true,
    define: true,
    forall: true,
    exists: true,
    in: true,
    where: true,
    and: true,
    or: true,
    not: true,
    implies: true,
    true: true,
    false: true,
    null: true
};

var TWO = {
    '->': true,
    '==': true,
    '!=': true,
    '<=': true,
    '>=': true,
    '&&': true,
    '||': true,
    '=>': true
};

// Set by the module loader at the bottom of this file.
var leanFix;

var DEFAULT_SCOPE = 'ROOT';
var DEFAULT_SET_NAME = 'Constraints';
// The scope after `for` may be a quoted concept key (docs/naming.md).
var SCOPE = '(?:[A-Za-z_]\\w*|«[^»\\n]*»)';
var HEADER_NAMED = new RegExp('constraintset\\s+([A-Za-z_]\\w*)\\s+for\\s+' + SCOPE);
var HEADER_AT_START = new RegExp('^[ \\t]*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+' + SCOPE + '[ \\t]*\\r?\\n?');
var HEADER_ANYWHERE = new RegExp('[ \\t]*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+' + SCOPE + '[ \\t]*\\r?\\n?');

function unquote(word) {
    var text = String(word || '');
    return text.charAt(0) === '«' && text.charAt(text.length - 1) === '»' ? text.slice(1, -1) : text;
}

/** The concept key a constraint set is for, without quotes. */
function scopeInText(text) {
    var match = String(text || '').match(new RegExp('^\\s*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+(' + SCOPE + ')', 'm'));
    return match ? unquote(match[1]) : '';
}

function ensureHeader(text, scope) {
    var source = String(text || '').replace(/^\uFEFF/, '');
    var found = source.match(HEADER_NAMED);
    var useScope = scope || scopeInText(source) || DEFAULT_SCOPE;
    var name = found ? found[1] : DEFAULT_SET_NAME;
    var line = 'constraintset ' + name + ' for ' + leanFix.leanAtom(useScope);
    var body = source;

    if (HEADER_AT_START.test(source)) {
        body = source.replace(HEADER_AT_START, '');
    } else if (HEADER_ANYWHERE.test(source)) {
        body = source.replace(HEADER_ANYWHERE, '');
    }
    if (body === '') {
        return line + '\n';
    }
    if (body.charAt(0) === '\n' || body.charAt(0) === '\r') {
        return line + body;
    }
    return line + '\n' + body;
}

function applyScope(text, scope) {
    return ensureHeader(text, scope || scopeInText(text) || DEFAULT_SCOPE);
}

function readStored(raw) {
    if (typeof raw !== 'string' || raw === '') {
        return {text: '', scope: ''};
    }
    var trimmed = raw.trim();
    if (trimmed.charAt(0) === '{') {
        try {
            var parsed = JSON.parse(trimmed);
            if (parsed && typeof parsed === 'object') {
                if (typeof parsed.text === 'string' || typeof parsed.scope === 'string') {
                    var text = typeof parsed.text === 'string' ? parsed.text : '';
                    var scope = typeof parsed.scope === 'string' && parsed.scope
                        ? parsed.scope
                        : scopeInText(text);
                    return {text: text, scope: scope};
                }
                if (Object.prototype.hasOwnProperty.call(parsed, 'fix') ||
                        Object.prototype.hasOwnProperty.call(parsed, 'user')) {
                    return {text: '', scope: ''};
                }
            }
        } catch (err) {
            return {text: raw, scope: scopeInText(raw)};
        }
    }
    return {text: raw, scope: scopeInText(raw)};
}

function writeStored(text, scope) {
    return JSON.stringify({
        text: text || '',
        scope: scope || ''
    });
}

function fail(at, message) {
    var error = new Error(message);
    error.at = at;
    return error;
}

function tokenize(text) {
    var tokens = [];
    var i = 0;
    var n = text.length;

    while (i < n) {
        var c = text.charAt(i);
        if (c === ' ' || c === '\t' || c === '\n' || c === '\r') {
            i += 1;
            continue;
        }
        if (c === '/' && text.charAt(i + 1) === '/') {
            while (i < n && text.charAt(i) !== '\n') {
                i += 1;
            }
            continue;
        }
        if (c === '"') {
            var j = i + 1;
            var str = '';
            while (j < n && text.charAt(j) !== '"') {
                if (text.charAt(j) === '\\' && j + 1 < n) {
                    j += 1;
                    str += text.charAt(j);
                } else {
                    str += text.charAt(j);
                }
                j += 1;
            }
            if (j >= n) {
                throw fail(i, 'A string is missing its closing quote.');
            }
            tokens.push({k: 'str', v: str, at: i});
            i = j + 1;
            continue;
        }
        if (/[0-9]/.test(c)) {
            j = i + 1;
            while (j < n && /[0-9.]/.test(text.charAt(j))) {
                j += 1;
            }
            tokens.push({k: 'num', v: Number(text.slice(i, j)), at: i});
            i = j;
            continue;
        }
        if (c === '«') {
            // A quoted name: everything up to », as in Lean (docs/naming.md).
            j = text.indexOf('»', i + 1);
            if (j === -1 || text.slice(i + 1, j).indexOf('\n') !== -1) {
                throw fail(i, 'A name opened with « is not closed with » on the same line.');
            }
            tokens.push({k: 'ident', v: text.slice(i + 1, j), at: i});
            i = j + 1;
            continue;
        }
        if (/[A-Za-z_]/.test(c)) {
            j = i + 1;
            while (j < n && /[A-Za-z0-9_]/.test(text.charAt(j))) {
                j += 1;
            }
            var word = text.slice(i, j);
            tokens.push({k: KEYWORDS[word] ? word : 'ident', v: word, at: i});
            i = j;
            continue;
        }
        var two = text.slice(i, i + 2);
        if (TWO[two]) {
            tokens.push({k: two, v: two, at: i});
            i += 2;
            continue;
        }
        if ('()[],.:!=<>'.indexOf(c) !== -1) {
            tokens.push({k: c, v: c, at: i});
            i += 1;
            continue;
        }
        throw fail(i, 'Unexpected character "' + c + '".');
    }
    tokens.push({k: 'eof', v: '', at: n});
    return tokens;
}

function Parser(tokens) {
    this.tokens = tokens;
    this.pos = 0;
}

Parser.prototype.peek = function () {
    return this.tokens[this.pos];
};

Parser.prototype.at = function (kind) {
    return this.peek().k === kind;
};

Parser.prototype.next = function () {
    return this.tokens[this.pos++];
};

Parser.prototype.expect = function (kind) {
    if (!this.at(kind)) {
        var found = this.peek();
        throw fail(found.at, 'Expected ' + kind + ' but found "' + (found.v || found.k) + '".');
    }
    return this.next();
};

Parser.prototype.parseDocument = function () {
    var defines = [];
    var constraints = [];
    var scope = '';
    var uses = [];
    while (!this.at('eof')) {
        if (this.at('constraintset')) {
            this.next();
            this.expect('ident');
            this.expect('for');
            scope = this.expect('ident').v;
        } else if (this.at('ident') && this.peek().v === 'uses') {
            // `uses PassiveCircuits`: a theory of how the models behave, for rules with `always`.
            this.next();
            uses.push(this.expect('ident').v);
        } else if (this.at('define')) {
            defines.push(this.parseDefine());
        } else if (this.at('constraint')) {
            constraints.push(this.parseConstraint());
        } else {
            var found = this.peek();
            throw fail(found.at, 'Expected a constraint, definition, or constraint set, found "' +
                (found.v || found.k) + '".');
        }
    }
    return {scope: scope, uses: uses, defines: defines, constraints: constraints};
};

Parser.prototype.parseDefine = function () {
    this.expect('define');
    var name = this.expect('ident').v;
    var params = [];
    this.expect('(');
    if (!this.at(')')) {
        params.push(this.expect('ident').v);
        while (this.at(',')) {
            this.next();
            params.push(this.expect('ident').v);
        }
    }
    this.expect(')');
    this.expect('=');
    return {name: name, params: params, body: this.parseExpr()};
};

Parser.prototype.parseConstraint = function () {
    this.expect('constraint');
    var name = this.expect('ident').v;
    var severity = 'error';
    if (this.at('[')) {
        this.next();
        severity = this.expect('ident').v;
        this.expect(']');
        if (severity !== 'error' && severity !== 'warning' && severity !== 'info') {
            severity = 'error';
        }
    }
    return {name: name, severity: severity, body: this.parseExpr()};
};

var TEMPORAL = {always: true, never: true, eventually: true};

Parser.prototype.parseExpr = function () {
    if (this.at('forall') || this.at('exists') || this.atOne()) {
        return this.parseQuantifier();
    }
    // `always P`, `never P`, `eventually P`: over the runs of the language (docs/always.md). Not reserved words: a name is
    // never followed by another name, a bracket, a number or `not` here.
    if (this.at('ident') && TEMPORAL[this.peek().v] &&
            ['ident', '(', 'num', 'not', '!', 'str', 'true', 'false'].indexOf(this.tokens[this.pos + 1].k) !== -1) {
        var word = this.next().v;
        return {k: 'always', word: word, body: this.parseImplies()};
    }
    return this.parseImplies();
};

// `one x in T: ...`: exactly one. Not a reserved word, so a variable may still be called one.
Parser.prototype.atOne = function () {
    var name = this.tokens[this.pos + 1];
    var within = this.tokens[this.pos + 2];
    return this.at('ident') && this.peek().v === 'one' && !!name && name.k === 'ident' && !!within && within.k === 'in';
};

Parser.prototype.parseQuantifier = function () {
    var quantifier = this.atOne() ? this.next().v : this.next().k;
    var variable = this.expect('ident').v;
    this.expect('in');
    var domain = this.expect('ident').v;
    var within = 'children';
    var below = null;
    // `descendants(T)`: every T anywhere below the scope, not only its direct children.
    if (domain === 'descendants' && this.at('(')) {
        this.next();
        domain = this.expect('ident').v;
        // `descendants(T, m)`: every T below m, which an enclosing quantifier ranges over.
        if (this.at(',')) {
            this.next();
            below = this.expect('ident').v;
        }
        this.expect(')');
        within = 'descendants';
    }
    var condition = null;
    if (this.at('where')) {
        this.next();
        condition = this.parseImplies();
    }
    this.expect(':');
    return {
        k: 'quant',
        q: quantifier,
        variable: variable,
        domain: domain,
        within: within,
        below: below,
        condition: condition,
        body: this.parseExpr()
    };
};

Parser.prototype.parseImplies = function () {
    var left = this.parseOr();
    if (this.at('implies') || this.at('=>')) {
        this.next();
        return {k: 'bin', op: 'implies', left: left, right: this.parseImplies()};
    }
    return left;
};

Parser.prototype.parseOr = function () {
    var left = this.parseAnd();
    while (this.at('or') || this.at('||')) {
        this.next();
        left = {k: 'bin', op: 'or', left: left, right: this.parseAnd()};
    }
    return left;
};

Parser.prototype.parseAnd = function () {
    var left = this.parseNot();
    while (this.at('and') || this.at('&&')) {
        this.next();
        left = {k: 'bin', op: 'and', left: left, right: this.parseNot()};
    }
    return left;
};

Parser.prototype.parseNot = function () {
    if (this.at('not') || this.at('!')) {
        this.next();
        return {k: 'not', expr: this.parseNot()};
    }
    return this.parseComparison();
};

Parser.prototype.parseComparison = function () {
    var left = this.parsePrimary();
    var ops = {'==': true, '!=': true, '<': true, '>': true, '<=': true, '>=': true, in: true};
    while (ops[this.peek().k]) {
        var op = this.next().k;
        left = {k: 'bin', op: op, left: left, right: this.parsePrimary()};
    }
    return left;
};

Parser.prototype.parsePrimary = function () {
    if (this.at('true') || this.at('false')) {
        return {k: 'bool', v: this.next().k === 'true'};
    }
    if (this.at('null')) {
        this.next();
        return {k: 'null'};
    }
    if (this.at('num')) {
        return {k: 'num', v: this.next().v};
    }
    if (this.at('str')) {
        return {k: 'str', v: this.next().v};
    }
    if (this.at('(')) {
        this.next();
        var inner = this.parseExpr();
        this.expect(')');
        return this.parsePostfix(inner);
    }
    if (this.at('ident')) {
        var name = this.next().v;
        if (this.at('(')) {
            return this.parsePostfix(this.parseCall(name));
        }
        return this.parsePostfix({k: 'name', name: name});
    }
    var found = this.peek();
    throw fail(found.at, 'Expected an expression but found "' + (found.v || found.k) + '".');
};

Parser.prototype.parseCall = function (name) {
    var args = [];
    this.expect('(');
    if (!this.at(')')) {
        args.push(this.parseExpr());
        while (this.at(',')) {
            this.next();
            args.push(this.parseExpr());
        }
    }
    this.expect(')');
    if (name === 'all' || name === 'any') {
        return quantOver(name, args);
    }
    return {k: 'call', name: name, args: args};
};

/**
 * `all(x in C, cond)` and `any(x in C, cond)`: for every, or for some, element x of the collection C. Unlike `forall`, C may be
 * any collection: `descendants(T)`, `pointingTo(...)`, a set, `.children` or `.siblings`.
 */
function quantOver(name, args) {
    var binder = args[0];
    if (args.length !== 2 || !binder || binder.k !== 'bin' || binder.op !== 'in' || binder.left.k !== 'name') {
        throw fail(0, name + ' takes an element of a collection and a condition, as in ' + name +
            '(c in s.children, c.name != "").');
    }
    return {
        k: 'quant',
        q: name === 'all' ? 'forall' : 'exists',
        variable: binder.left.name,
        domain: null,
        within: 'collection',
        collection: binder.right,
        below: null,
        condition: null,
        body: args[1]
    };
}

Parser.prototype.parsePostfix = function (expr) {
    while (this.at('.') || this.at('->') || this.at('[')) {
        if (this.at('.')) {
            this.next();
            expr = {k: 'attr', expr: expr, name: this.expect('ident').v};
        } else if (this.at('->')) {
            this.next();
            expr = {k: 'ptr', expr: expr, name: this.expect('ident').v};
        } else {
            this.next();
            var index;
            if (this.at('ident') && this.tokens[this.pos + 1] && this.tokens[this.pos + 1].k === ']') {
                index = {k: 'str', v: this.next().v};
            } else {
                index = this.parseExpr();
            }
            this.expect(']');
            expr = {k: 'set', expr: expr, index: index};
        }
    }
    return expr;
};

function parseText(text) {
    return new Parser(tokenize(String(text || ''))).parseDocument();
}

// Names a `define` may not take: the forms of the language.
var BUILT_IN = {
    count: true, sum: true, isEmpty: true, unique: true, descendants: true, supported: true, pointingTo: true,
    reachableStd: true, reachableBy: true, connectedStd: true, all: true, any: true, children: true, parent: true,
    siblings: true, always: true, never: true, eventually: true, one: true, isSet: true, csvToStrings: true, isInt: true,
    stringToInt: true
};

// Copies an expression; `rename` maps variable names to others.
function copyExpr(expr, rename) {
    var out;
    var inner;
    if (Array.isArray(expr)) {
        return expr.map(function (item) { return copyExpr(item, rename); });
    }
    if (!expr || typeof expr !== 'object') {
        return expr;
    }
    if (expr.k === 'name' && Object.prototype.hasOwnProperty.call(rename, expr.name)) {
        return copyExpr(rename[expr.name], {});
    }
    out = {};
    inner = rename;
    if (expr.k === 'quant') {
        inner = Object.create(null);
        Object.keys(rename).forEach(function (key) { inner[key] = rename[key]; });
        delete inner[expr.variable];
    }
    Object.keys(expr).forEach(function (key) {
        // A domain or collection is read outside the variable that ranges over it.
        var scope = expr.k === 'quant' && (key === 'collection') ? rename : inner;
        out[key] = copyExpr(expr[key], scope);
    });
    if (expr.k === 'quant' && expr.below && Object.prototype.hasOwnProperty.call(rename, expr.below)) {
        var to = rename[expr.below];
        if (!to || to.k !== 'name') {
            throw fail(0, 'descendants(' + expr.domain + ', ' + expr.below + ') needs a variable in place of ' + expr.below + '.');
        }
        out.below = to.name;
    }
    return out;
}

// The variable names an expression uses anywhere, bound or free.
function namesIn(expr, found) {
    found = found || {};
    if (Array.isArray(expr)) {
        expr.forEach(function (item) { namesIn(item, found); });
    } else if (expr && typeof expr === 'object') {
        if (expr.k === 'name') {
            found[expr.name] = true;
        }
        if (expr.k === 'quant') {
            found[expr.variable] = true;
        }
        Object.keys(expr).forEach(function (key) { namesIn(expr[key], found); });
    }
    return found;
}

/**
 * The constraints with every call of a `define`d name replaced by its body, the arguments in place of the parameters. The
 * variables of a body are renamed where they would capture a name of an argument. A definition may use earlier ones and
 * later ones, but not itself.
 */
function expandDefines(parsed) {
    var defined = {};
    (parsed.defines || []).forEach(function (item) {
        if (BUILT_IN[item.name] || KEYWORDS[item.name]) {
            throw fail(0, 'define cannot give a new meaning to ' + item.name + ', which the language has.');
        }
        if (defined[item.name]) {
            throw fail(0, item.name + ' is defined twice.');
        }
        item.params.forEach(function (param, i) {
            if (item.params.indexOf(param) !== i) {
                throw fail(0, 'The definition of ' + item.name + ' names the parameter ' + param + ' twice.');
            }
        });
        defined[item.name] = item;
    });
    function expand(expr, using) {
        var item;
        var args;
        var taken;
        var rename;
        var body;
        if (Array.isArray(expr)) {
            return expr.map(function (part) { return expand(part, using); });
        }
        if (!expr || typeof expr !== 'object') {
            return expr;
        }
        if (expr.k === 'name' && defined[expr.name] && !defined[expr.name].params.length) {
            expr = {k: 'call', name: expr.name, args: []};
        }
        if (expr.k === 'call' && defined[expr.name]) {
            item = defined[expr.name];
            if (using.indexOf(item.name) !== -1) {
                throw fail(0, 'The definition of ' + item.name + ' uses itself' +
                    (using.length > 1 ? ', by way of ' + using.slice(using.indexOf(item.name) + 1).join(', ') : '') + '.');
            }
            if (expr.args.length !== item.params.length) {
                throw fail(0, item.name + ' takes ' + item.params.length + ' argument' + (item.params.length === 1 ? '' : 's') +
                    ' (' + item.params.join(', ') + '), not ' + expr.args.length + '.');
            }
            args = expand(expr.args, using);
            // Rename the body's own variables away from every name in the arguments.
            taken = namesIn(args);
            rename = Object.create(null);
            body = renameBound(item.body, taken, Object.assign(namesIn(item.body), taken));
            item.params.forEach(function (param, i) {
                rename[param] = args[i];
            });
            return expand(copyExpr(body, rename), using.concat(item.name));
        }
        var out = {};
        Object.keys(expr).forEach(function (key) {
            out[key] = expand(expr[key], using);
        });
        return out;
    }
    return (parsed.constraints || []).map(function (constraint) {
        return Object.assign({}, constraint, {body: expand(constraint.body, [])});
    });
}

// The expression with each quantified variable that is in `taken` renamed to a fresh name.
function renameBound(expr, taken, avoid) {
    var counter = 0;
    function fresh(name) {
        var candidate;
        do {
            counter += 1;
            candidate = name + '_' + counter;
        } while (avoid[candidate]);
        avoid[candidate] = true;
        return candidate;
    }
    function walk(part, rename) {
        var out;
        if (Array.isArray(part)) {
            return part.map(function (item) { return walk(item, rename); });
        }
        if (!part || typeof part !== 'object') {
            return part;
        }
        if (part.k === 'name') {
            return Object.prototype.hasOwnProperty.call(rename, part.name) ? {k: 'name', name: rename[part.name]} : part;
        }
        out = {};
        if (part.k === 'quant') {
            var inner = Object.assign(Object.create(null), rename);
            var variable = part.variable;
            if (taken[variable]) {
                variable = fresh(variable);
                inner[part.variable] = variable;
            } else {
                delete inner[part.variable];
            }
            Object.keys(part).forEach(function (key) {
                out[key] = walk(part[key], key === 'collection' ? rename : inner);
            });
            out.variable = variable;
            if (part.below && Object.prototype.hasOwnProperty.call(rename, part.below)) {
                out.below = rename[part.below];
            }
            return out;
        }
        Object.keys(part).forEach(function (key) {
            out[key] = walk(part[key], rename);
        });
        return out;
    }
    return walk(expr, Object.create(null));
}

// Forms that the language once had and that read differently now.
var REPLACED = {
    reachableVia: 'reachableVia is now reachableStd(a, b, Connection, directed) or reachableStd(a, b, Connection, undirected): ' +
        'it follows the src and dst pointers of the connections, in one direction or in both.',
    connected: 'connected is now connectedStd(a, b, Connection, directed) or connectedStd(a, b, Connection, undirected): ' +
        'it reads the src and dst pointers of the connections, in one direction or in both.'
};

function notInLean(name) {
    return REPLACED[name] || 'The Lean check does not accept ' + name + ' yet.';
}

function checkText(text) {
    var parsed;
    var found = {};

    function walk(part) {
        if (!part || typeof part !== 'object') {
            return;
        }
        if (part.k === 'call' && REPLACED[part.name]) {
            found[part.name] = true;
        }
        Object.keys(part).forEach(function (key) {
            walk(part[key]);
        });
    }

    try {
        parsed = parseText(text);
    } catch (err) {
        return {
            ok: false,
            messages: [{severity: 'error', message: err.message || String(err)}]
        };
    }
    try {
        walk(expandDefines(parsed));
    } catch (err) {
        return {ok: false, messages: [{severity: 'error', message: err.message || String(err)}]};
    }
    return {
        ok: !Object.keys(found).length,
        messages: Object.keys(found).map(function (name) {
            return {severity: 'error', message: notInLean(name)};
        })
    };
}

var api = {
    DEFAULT_SCOPE: DEFAULT_SCOPE,
    scopeInText: scopeInText,
    ensureHeader: ensureHeader,
    applyScope: applyScope,
    readStored: readStored,
    writeStored: writeStored,
    parseText: parseText,
    tokenize: tokenize,
    checkText: checkText,
    expandDefines: expandDefines,
    REPLACED: REPLACED,
    BUILT_IN: BUILT_IN,
    notInLean: notInLean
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
