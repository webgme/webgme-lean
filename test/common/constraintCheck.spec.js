/*eslint-env node, mocha*/

var assert = require('assert'),
    check = require('../../src/common/constraintCheck');

var counterText = [
    'constraintset CounterConstraints for StateChart',
    'constraint ExactlyOneInit [error]',
    'count(Init) == 1',
    'constraint ExactlyOneEnd [error]',
    'count(End) == 1'
].join('\n');

describe('constraintCheck', function () {
    it('reads a plain constraint string and the scope written in it', function () {
        var stored = check.readStored(counterText);
        assert.strictEqual(stored.scope, 'StateChart');
        assert.strictEqual(stored.text, counterText);
    });

    it('reads the scope stored beside the text', function () {
        var raw = check.writeStored('constraint A [error]\ntrue', 'State');
        var stored = check.readStored(raw);
        assert.strictEqual(stored.scope, 'State');
        assert.strictEqual(stored.text, 'constraint A [error]\ntrue');
    });

    it('ignores the old fix and user registry', function () {
        var stored = check.readStored('{"fix":"lean","user":""}');
        assert.strictEqual(stored.text, '');
        assert.strictEqual(stored.scope, '');
    });

    it('rewrites the constraint set when the scope changes', function () {
        var next = check.applyScope(counterText, 'Machine');
        assert.ok(next.indexOf('constraintset CounterConstraints for Machine') === 0);
    });

    it('keeps a constraint set line for ROOT when the text is empty', function () {
        assert.strictEqual(
            check.ensureHeader('', ''),
            'constraintset Constraints for ROOT\n'
        );
    });

    it('puts the constraint set line first and keeps its name', function () {
        var next = check.ensureHeader('constraint A [error]\ntrue', 'ROOT');
        assert.strictEqual(next.split('\n')[0], 'constraintset Constraints for ROOT');
        assert.ok(next.indexOf('constraint A [error]') > 0);

        next = check.ensureHeader(counterText, 'ROOT');
        assert.strictEqual(next.split('\n')[0], 'constraintset CounterConstraints for ROOT');
        assert.strictEqual(check.ensureHeader(next, 'ROOT'), next);
    });

    it('parses a constraint set', function () {
        var report = check.checkText(counterText);
        assert.strictEqual(report.ok, true);
        assert.deepStrictEqual(report.messages, []);
    });

    it('reads descendants(T) as a quantifier domain', function () {
        var parsed = check.parseText('constraint A [error]\nforall h in descendants(Hazard): true\n' +
            'constraint B [error]\nforall h in Hazard: true');
        assert.strictEqual(parsed.constraints[0].body.domain, 'Hazard');
        assert.strictEqual(parsed.constraints[0].body.within, 'descendants');
        assert.strictEqual(parsed.constraints[1].body.within, 'children');
    });

    it('reports a constraint that does not parse', function () {
        var report = check.checkText('constraint Broken [error]\nforall');
        assert.strictEqual(report.ok, false);
        assert.strictEqual(report.messages[0].severity, 'error');
        assert.ok(report.messages[0].message);
    });

    it('accepts define, all, any, pointingTo and siblings, and names the forms that were replaced', function () {
        var checked = check.checkText('constraintset C for State\ndefine f(x) = true\nconstraint A [error]\n' +
            'forall s in State: f(s) and isEmpty(pointingTo(s, Transition, "src")) and count(s.siblings) == 0 and ' +
            'all(x in s.siblings, true) and any(x in s.children, true)');
        assert.strictEqual(checked.ok, true, JSON.stringify(checked.messages));
        checked = check.checkText('constraint A [error]\nforall s in State: reachableVia(s, s, T, "a", "b") and connected(s, s, "p")');
        assert.deepStrictEqual(checked.messages.map(function (item) { return item.message.split(':')[0]; }), [
            'reachableVia is now reachableStd(a, b, Connection, directed) or reachableStd(a, b, Connection, undirected)',
            'connected is now connectedStd(a, b, Connection, directed) or connectedStd(a, b, Connection, undirected)']);
    });

    it('puts the body of a definition in place of each call', function () {
        var parsed = check.parseText('define fed(s) = exists f in Flow: f->dst == s\nconstraint A [error]\n' +
            'forall f in State: fed(f)');
        var body = check.expandDefines(parsed)[0].body.body;
        assert.strictEqual(body.k, 'quant');
        // The body's own f is renamed, so that it does not capture the argument f.
        assert.notStrictEqual(body.variable, 'f');
        assert.deepStrictEqual(body.body.right, {k: 'name', name: 'f'});
    });

    it('reads all(x in C, ...) and any(x in C, ...) as quantifiers over a collection', function () {
        var body = check.parseText('constraint A [error]\nany(c in s.children, c.name == "x")').constraints[0].body;
        assert.strictEqual(body.k, 'quant');
        assert.strictEqual(body.q, 'exists');
        assert.strictEqual(body.within, 'collection');
        assert.deepStrictEqual(body.collection, {k: 'attr', expr: {k: 'name', name: 's'}, name: 'children'});
    });
});
