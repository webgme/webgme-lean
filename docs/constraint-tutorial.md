# Writing rules: a tutorial

Every rule here is about **SignalFlowSystem**, a sample that comes with WebGME, so you can try it: create a project from that seed, open
**FM Receiver**, choose the *ConstraintManager* tab and the scope **Compound**, paste a rule, and press the play button
([the steps in detail](https://github.com/webgme/webgme-lean#try-it)). The comment `// Result:` says what the check finds on FM Receiver. A test runs all of them.

1. [The sample](#the-sample)
2. [A first rule](#a-first-rule)
3. [The scope](#the-scope)
4. [Every, some, exactly one](#every-some-exactly-one)
5. [Reading an element](#reading-an-element)
6. [Combining conditions](#combining-conditions)
7. [Counting and uniqueness](#counting-and-uniqueness)
8. [Any collection: all, any, pointingTo, siblings](#any-collection-all-any-pointingto-siblings)
9. [Names and numbers in a text: csvToStrings, isInt, stringToInt](#names-and-numbers-in-a-text-csvtostrings-isint-stringtoint)
9. [Following connections](#following-connections)
10. [Giving a part of a rule a name](#giving-a-part-of-a-rule-a-name)
11. [Functions written in Lean](#functions-written-in-lean)
12. [Common patterns](#common-patterns)
13. [When a rule does not work](#when-a-rule-does-not-work)
14. [Reference](#reference)

## The sample

FM Receiver is a radio: blocks that pass signals to each other. These are the concepts of its language, as the *Meta* tab shows them:

| Concept | What it is | Holds |
| --- | --- | --- |
| `Compound` | a block made of other blocks | attribute `name`, pointer `assign` to the hardware |
| `Primitive` | a block that is not divided further | attribute `function`, pointer `assign` |
| `Processing` | either of the two; `Compound` and `Primitive` are kinds of it | |
| `Input`, `Output` | where signals enter and leave a block; both are kinds of `Port` | |
| `Flow` | a connection between two ports | pointers `src` and `dst` |
| `Parameter` | a setting of a block | attributes `DataType`, `InitValue`, `Size` |

Every element also has a `name`. In your own project, use the names of your own concepts. The editor completes them.

## A first rule

```constraints
constraintset Tutorial for Compound

constraint ParametersTyped [error]
// Every parameter says what type of data it holds.
// Result: Holds
forall p in descendants(Parameter): p.DataType != ""
```

- `constraintset Tutorial for Compound` names the set and its scope. It is the first line, once, above all rules.
- `constraint ParametersTyped [error]` names the rule. The word in brackets is `error`, `warning` or `info`. It is for the reader:
  the check treats all three the same.
- A comment starts with `//`.
- The rule itself reads: for every `Parameter` `p` at any depth, the attribute `DataType` of `p` is not empty.

## The scope

`for Compound` says that the rules are about **one** `Compound` and what is in it. When you run the check you choose which one. A
project can have many, and each is checked by itself.

A concept name stands for elements in that scope:

| Written | Means |
| --- | --- |
| `Primitive` | the primitives **directly** in the chosen block |
| `descendants(Primitive)` | the primitives at any depth |
| `descendants(Primitive, b)` | the primitives below the element `b` |

The difference matters. FM Receiver has primitives of its own, and others inside its sub-blocks:

```constraints
constraint AtMostSix [error]
// Result: Holds
count(Primitive) <= 6

constraint AtMostSixAnywhere [error]
// Result: Broken
count(descendants(Primitive)) <= 6
```

A kind counts as what it is a kind of: `descendants(Port)` has all inputs and outputs.

## Every, some, exactly one

| Form | Is true when |
| --- | --- |
| `forall x in T: rule` | `rule` is true for every `x`, also when there is none |
| `exists x in T: rule` | it is true for at least one |
| `one x in T: rule` | it is true for exactly one |

Each may have a filter before the colon, `where`, and they can be nested:

```constraints
constraint HasSpeakers [error]
// Result: Holds
exists p in Primitive: p.name == "Speakers"

constraint OneMixer [error]
// Result: Holds
one c in Compound: c.name == "Mixer"

constraint InputsFed [error]
// Every input gets a signal.
// Result: Broken at 1 element
forall i in descendants(Input): exists f in descendants(Flow): f->dst == i

constraint SizesPositive [error]
// Result: Holds
forall p in descendants(Parameter) where p.Size != 0: p.Size > 0

constraint BlocksHaveOutputs [error]
// The speakers and the display have none.
// Result: Broken at 2 elements
forall b in Processing: exists o in descendants(Output, b): true
```

When a `forall` is broken, the check names the elements for which it fails. For `exists` there is no single element to name.

## Reading an element

| Written | Means |
| --- | --- |
| `x.name` | an attribute |
| `x->dst` | the element a pointer leads to |
| `x[set]` | the members of a set |
| `x.parent` | the element that `x` is in |
| `x.children` | the elements in `x` |
| `x.siblings` | the other elements in the parent of `x` |

Three signs are needed because an attribute, a pointer and a set may have the same name.

```constraints
constraint FunctionsNamed [warning]
// Result: Broken at 8 elements
forall p in descendants(Primitive): p.function != ""

constraint FlowsConnected [error]
// Both ends of every flow are set.
// Result: Holds
forall f in descendants(Flow): f->src != null and f->dst != null

constraint NotIntoItself [error]
// Result: Holds
forall f in descendants(Flow): f->src != f->dst

constraint NothingFromSpeakers [error]
// Result: Holds
forall f in descendants(Flow): f->src.name != "Speakers"

constraint NoEmptyBlocks [error]
// Result: Holds
forall b in Processing: !isEmpty(b.children)
```

**`x->p != null`** asks whether the pointer has a target, even if the target is outside the chosen block. WebGME also lets a pointer
be set to null: set, but with no target. `== null` is true for a null pointer and for an unset one alike; to tell them apart, write
`isSet(x->p)`, which is true for a target and for null, and false only when the pointer is unset. Reading on, as in `f->src.name`,
sees only targets inside it. If there is none, `==` is false and `!=` is true, and `<` is refused.

Reading on works when the pointer leads to one concept. If it can lead to several, the check says so. Compare the target with an
element instead: `exists t in descendants(T): x->p == t and t.name == "..."`.

## Combining conditions

`and`, `or`, `not` (or `!`) and `implies`. `a implies b` is false only when `a` is true and `b` is not.

```constraints
constraint IntegersStart [warning]
// A parameter of type Integer has a start value.
// Result: Holds
forall p in descendants(Parameter): p.DataType == "Integer" implies p.InitValue != ""

constraint FedOrDisplay [error]
// Every input gets a signal, or it belongs to the display.
// Result: Broken at 1 element
forall i in descendants(Input):
  (exists f in descendants(Flow): f->dst == i) or (exists b in Compound: b.name == "FFT Display" and i.parent == b)
```

Put a `forall`, `exists` or `one` in parentheses when something follows it. Without them it reaches to the end of the rule.

Compare text with `==` and `!=`, and numbers also with `<`, `<=`, `>`, `>=`.

## Counting and uniqueness

```constraints
constraint FewInputs [error]
// No block has more than eight inputs, counting those of the blocks in it.
// Result: Holds
forall b in descendants(Processing): count(descendants(Input, b)) <= 8

constraint BlockNamesUnique [error]
// Result: Holds
unique(Processing, name)

constraint PortNamesUnique [error]
// Result: Broken at 16 elements
unique(descendants(Port), name)
```

`unique(T, attribute)` works for text, whole numbers and true/false.

## Any collection: all, any, pointingTo, siblings

`forall` and `exists` range over the elements of a concept. `all` and `any` range over any collection:

| Form | Is true when |
| --- | --- |
| `all(x in C, rule)` | `rule` is true for every `x` in `C`, also when there is none |
| `any(x in C, rule)` | it is true for at least one |

`C` can be a concept, `descendants(...)`, a set `y[set]`, `y.children`, `y.siblings` or `pointingTo(y, T, "pointer")`, the elements of
concept `T` whose pointer leads to `y`. Children and siblings can be of any concept, so only what every element has can be read from
them, such as `name`.

```constraints
constraint OneSignalEach [error]
// No input gets more than one signal.
// Result: Broken at 1 element
forall i in descendants(Input): count(pointingTo(i, Flow, "dst")) <= 1

constraint OutputsUsed [warning]
// Every output sends a signal somewhere.
// Result: Holds
forall o in descendants(Output): any(f in pointingTo(o, Flow, "src"), f->dst != null)

constraint PartsNamed [error]
// Result: Holds
forall b in descendants(Compound): all(c in b.children, c.name != "")

constraint PortNamesUniqueInBlock [error]
// Two ports of one block never share a name, unlike PortNamesUnique, which compares all ports.
// Result: Holds
forall p in descendants(Port): all(q in p.siblings, q.name != p.name)
```

`x.siblings` is empty for the chosen element itself: the check does not read what is around it. As with `forall` inside `forall`, a broken
`all` names the inner element, the one for which the rule fails.

## Names and numbers in a text: csvToStrings, isInt, stringToInt

Some languages keep a list of names, or a number, in a text attribute. Three functions read them:

| Written | Gives |
| --- | --- |
| `csvToStrings(x.a)` | the names in the text, cut at each comma, without blanks at their ends; empty pieces are left out |
| `isInt(x.a)` | true when the text is a whole number, such as `"12"`, `" -3 "` or `"+4"`; not `"1.5"` or `""` |
| `stringToInt(x.a)` | that number, or 0 when the text is none |

`all` and `any` range over the names of `csvToStrings`. A DesignBIP component type, for instance, lists in a data item the transitions it
may be read at, as text:

```
forall d in descendants(DataOut):
  all(n in csvToStrings(d.ports), exists t in descendants(Transition): t.parent == d.parent and t.name == n)
```

On the sample:

```constraints
constraint IntegerStartsAreNumbers [warning]
// A parameter of type Integer starts at a whole number.
// Result: Holds
forall p in descendants(Parameter): p.DataType == "Integer" implies isInt(p.InitValue) and stringToInt(p.InitValue) >= 0
```

The three are written in Lean (`lean/WebGMELean/Text.lean`); the check calls those very functions, and what a rule means is stated with
them, so a rule that uses them is proved to say what it means like any other.

## Following connections

`supported(x, Connection, End)` follows connections from `x`, from their `src` to their `dst`, until they reach an `End`. It is true when
**every** way leads to an `End` and none runs in a circle. It was made for safety arguments, where every claim must end in evidence:

```
forall g in descendants(Goal): supported(g, SupportedBy, Solution, SupportRef->Ref)
```

The last part is optional: a `SupportRef` stands for the element that its pointer `Ref` names. In the radio it can follow signals:

```constraints
constraint OutputsArrive [error]
// Every output leads to an input.
// Result: Holds
forall o in descendants(Output): supported(o, Flow, Input)
```

The check names the element where a way breaks off, not every element before it.

Three more forms read connections. Each says whether a connection is read only from its `src` to its `dst`, or in both directions:
WebGME stores both kinds with the same two pointers, so the rule has to say which it means. `Std` in the name says that they read the
standard pointers `src` and `dst`.

| Form | Is true when |
| --- | --- |
| `connectedStd(a, b, Connection, directed)` | a `Connection` runs from `a` to `b` |
| `connectedStd(a, b, Connection, undirected)` | a `Connection` runs between `a` and `b`, in either direction |
| `reachableStd(a, b, Connection, directed)` | a chain of one or more `Connection`s leads from `a` to `b`, each from its `src` to its `dst` |
| `reachableStd(a, b, Connection, undirected)` | the same, with each connection read in either direction |
| `reachableBy(a, b, "pointer")` | following the pointer one or more times leads from `a` to `b` |

```constraints
constraint OutputsWired [error]
// Every output is wired straight to an input.
// Result: Broken at 3 elements
forall o in descendants(Output): exists i in descendants(Input): connectedStd(o, i, Flow, directed)

constraint PortsJoined [warning]
// Every port is wired to some other port, in either direction.
// Result: Broken at 1 element
forall p in descendants(Port): exists q in descendants(Port): connectedStd(p, q, Flow, undirected)

constraint InputsReached [error]
// Every input is reached from some output, over as many flows as it takes.
// Result: Broken at 1 element
forall i in descendants(Input): exists o in descendants(Output): reachableStd(o, i, Flow, directed)

constraint NoFeedback [warning]
// No signal comes back to the port it left.
// Result: Holds
forall p in descendants(Port): not reachableStd(p, p, Flow, directed)
```

A chain has at least one step, so `reachableStd(p, p, ...)` asks whether `p` lies on a circle. Write `a == b or reachableStd(a, b, ...)`
to count `a` itself. `reachableBy` is for languages where an element names the next one, such as a list of steps:

```
forall s in descendants(Step): s.name == "Start" or (exists t in descendants(Step): t.name == "Start" and reachableBy(t, s, "next"))
```

The forms `reachableVia(...)` and `connected(...)` of earlier versions are replaced by these. The check says so when it meets them.

## Giving a part of a rule a name

`define` gives a part of a rule a name, so that several rules can use it and read more easily. It is written once, above or between
the rules, and used like a function:

```constraints
define fed(i) = exists f in descendants(Flow): f->dst == i
define display(i) = exists b in Compound: b.name == "FFT Display" and i.parent == b

constraint FedOrDisplayAgain [error]
// The same as FedOrDisplay below, with its two parts named.
// Result: Broken at 1 element
forall i in descendants(Input): fed(i) or display(i)
```

The check puts the definition in place of each call, so Lean proves the rule as if it were written out. A definition may use other
definitions, but not itself. The names of the language, such as `count`, cannot be defined again.

## Functions written in Lean

Some conditions are easier to write in Lean than in this language. An administrator of the server can put such functions in a
*theory*, and a set names the theory with `uses`:

```
uses NetHelpers

constraint Fed [error]
forall s in descendants(State): fedAtMost(s, 1)
```

Rules then call the functions by name, like those of the language. How to write a theory, and what the check does to make sure that
its proofs rest on nothing that Lean takes on trust, is in [always.md](always.md#functions-for-rules).

## Common patterns

| You want | Write |
| --- | --- |
| Something is filled in | `forall p in descendants(Parameter): p.DataType != ""` |
| A pointer has a target | `forall f in descendants(Flow): f->dst != null` |
| A pointer was set, maybe to null | `forall f in descendants(Flow): isSet(f->dst)` |
| Everything is covered by something | `forall i in descendants(Input): exists f in descendants(Flow): f->dst == i` |
| Nothing leads to it | `forall i in descendants(Input): not (exists f in descendants(Flow): f->dst == i)` |
| Nothing leads to it, shorter | `forall i in descendants(Input): isEmpty(pointingTo(i, Flow, "dst"))` |
| A way leads from one to the other | `forall i in descendants(Input): exists o in descendants(Output): reachableStd(o, i, Flow, directed)` |
| Something holds for every child | `forall b in descendants(Compound): all(c in b.children, c.name != "")` |
| Exactly one | `one c in Compound: c.name == "Mixer"` |
| No value twice | `unique(Processing, name)` |
| No value twice, but only among some | `forall a in T where ...: forall b in T where ...: a.name == b.name implies a == b` |
| A number in a range | `count(Flow) >= 1 and count(Flow) <= 20` |

## Over time: always, never, eventually

Rules about what happens while a system runs use `always`, `never` and `eventually`. They range over the language's runs, which a
theory declares once for the language ([always.md](always.md#runs)). For a statechart, a run starts in the InitState and moves along
transitions, and `active` is the state it is in:

```
uses StatechartRuns

constraint ErrorNeverReached [error]
never active.name == "Error"

constraint RunsEnd [warning]
eventually (exists e in EndState: e == active)
```

`always` and `never` are broken at the states that a run reaches; `eventually` at the place where runs stop, or go round in a circle,
before they get there. For Modelica, runs are the solutions of the equations: `forall c in Capacitor: always abs(c.v) <= 5`. A
language that declares no runs, such as the FM Receiver's, accepts the words, but such rules are *Not shown*.

## When a rule does not work

| The check says | Do this |
| --- | --- |
| *Not a valid rule* | Read the message: usually a name that the metamodel does not have, or a missing colon |
| *Holds*, but you expected a fault | Is the rule about direct children only? Use `descendants(T)`. Is there any `T` at all? A `forall` over nothing is true |
| *Processing has no attribute "function"*, for `p in Primitive` | The metamodel says that a block holds any `Processing`, and the rule sees only what all of those have. Write `descendants(Primitive)` |
| *No verdict* | The model may be too large for this rule, or the run was stopped. Choose a smaller element, or split the rule |

**Try every new rule on a model that should break it.** Lean proves what the rule says, not that it says what you meant.

Rules that read `.siblings`, `.children` inside `all` or `any`, or `reachableBy` need the whole model: they do not work with
"Constraints only".

## Reference

```
constraintset <Name> for <Concept>
uses <Theory>                                  // optional: runs, or functions written in Lean

define <name>(<parameter>, ...) = <part of a rule>   // optional, any number

constraint <Name> [error | warning | info]
// What the rule is for
<rule>
```

| Form | |
| --- | --- |
| `forall`, `exists`, `one` `x in <elements> [where <condition>]: <rule>` | every, some, exactly one |
| `T`, `descendants(T)`, `descendants(T, x)` | elements of concept `T`: direct children of the scope, at any depth, below `x` |
| `x.attribute`, `x->pointer`, `x[set]`, `x.parent`, `x.children`, `x.siblings` | reading an element |
| `csvToStrings(x.a)`, `isInt(x.a)`, `stringToInt(x.a)` | the names in a text, whether it is a whole number, and which |
| `all(x in <collection>, <rule>)`, `any(x in <collection>, <rule>)` | every, some, over any collection |
| `pointingTo(x, T, "pointer")` | the elements of `T` whose pointer leads to `x` |
| `and`, `or`, `not`, `!`, `implies` | combining |
| `==`, `!=`, `<`, `<=`, `>`, `>=`, `x in x2[set]`, `x in x2.children`, `x in x2.siblings` | comparing |
| `count(...)`, `isEmpty(...)`, `unique(<elements>, attribute)` | about a group of elements |
| `isSet(x->p)` | the pointer is set, to a target or to null |
| `supported(x, Connection, End[, Reference->pointer])` | every way from `x` ends in an `End` |
| `connectedStd(a, b, Connection, directed \| undirected)` | a connection runs from `a` to `b`, or between them |
| `reachableStd(a, b, Connection, directed \| undirected)` | a chain of connections leads from `a` to `b` |
| `reachableBy(a, b, "pointer")` | following the pointer leads from `a` to `b` |
| `<name>(...)` | a `define`, or a function of a theory |
| `always P`, `never P`, `eventually P` | over the runs of the language ([always.md](always.md#runs)) |
| `true`, `false`, `null`, `"text"`, `42`, `3.14` | values |

Names with spaces or dots are written `«like this»`, see [naming.md](naming.md). How each form becomes Lean is in
[lean-encoding.md](lean-encoding.md#constraints).
