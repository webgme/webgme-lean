# Lean encoding of a WebGME metamodel

CheckWithLean writes the open project's META, the rules and the chosen model as Lean code. This page says how.

Names (concepts, members, generated declarations) follow [naming.md](naming.md): a concept is named by its key, and anything that is not a plain Lean identifier is written in `«…»`.

The namespace is the project name. Rules are propositions about the scope, the concept after `for` (for the statechart example, `StateChart`); see [Constraints](#constraints).

## Concepts

Each meta concept is one section, opened by a line such as `-- State definitions`. The section holds that concept's structure. `extends` follows that concept's base. The chain starts at `FCO`, which declares `name`, `_containment`, `_parent`, and `_pointers`. A concept's own attributes, pointers, and sets are fields on its structure. A Lean structure cannot declare a field its parent already has, so when a subtype redefines an inherited attribute, pointer or set (WebGME allows this, for example to narrow its targets), the field keeps the type of the nearest ancestor that declares it. Library concepts extend their library's FCO (`«ALC_EP_Meta.FCO»`), which extends the host `FCO`.

`_id` is the node's identity. `_type` is the concept the node was created as, with one constructor per concept (`cState`, `cInitState`, `cFCO`). `Coe` upcasts a concept to its base. The created-as concept stays on `_type` after that upcast, so an `InitState` stored where a `State` is required is still `.cInitState`.

## Ids

A node's `_id` is its WebGME GUID, a 128-bit number: `5f0c1d2e-...` is `0x5f0c1d2e...`. A GUID stays with a node from one
version of a project to the next, through moves and renames, so the theorems of two versions name the same node by the same
number; a path names a node only within one commit. A copy gets a new GUID, as in WebGME. `_NodeId.guid` turns the number back
into WebGME's form for messages, and the plugin turns that into the node's path in the version checked. The kernel compares
numbers at once but text character by character, which is why the id is a number.

WebGME does not store a node's GUID: it combines the node's relid, its `_relguid` attribute and its container's GUID. The
plugin takes the GUIDs from WebGME's core; the second reader (below) works them out from the export by itself, and no verdict is
given if the two differ. That no two nodes share a GUID is the first of the structure claims.

## Project structure

Before any rule, the plugin checks in Lean that the project is in the shape that WebGME's core claims to keep it in
(`lean/WebGMELean/Structure.lean`, `src/common/projectStructure.js`). The claims are about the nodes the check relies on: the
checked part, the nodes its pointers and sets lead to, and all their containers and bases up to the root and the FCO. They name
no modeling language:

| Claim | Says |
| --- | --- |
| `GuidsUnique` | No two nodes share a GUID. |
| `NoLoops` | Following containers and bases from a node never returns to it. |
| `Containers` | Only the root has no container, there is one root, and every container is in the project. |
| `Bases` | Only the root, the FCO and the roots of libraries have no base, there is one FCO, and every base is in the project. |

The table given to Lean is a search tree by GUID: each node with the GUIDs of its container and base, its kind (root, FCO,
library root, other) and a rank. Each claim has a procedure, proved right once in `Structure.lean`, so a project's check is a
computation the kernel runs. For a project in shape, one pass over the table proves all four (`Structure_healthy`), and each
claim is a part of it (`Structure_X`); first the table is checked to be a search tree, so every node is found under its own
GUID. On the self-driving car's argument (11,298 nodes) this takes about 5 s, of which reading the table is 3 s. The ranks are a certificate, not a claim: `NoLoops` holds because each container
and base has a smaller rank. A broken claim has a theorem that names the nodes (`Structure_X_broken_at_n`, up to ten) and one
that states the negation (`Structure_X_broken`). With a GUID that repeats, there are no ranks, and `NoLoops` is left undecided.

If a claim is not proved, no rule is checked: each rule takes the project's shape for granted. The run record keeps the table
and its theorems (`ProjectStructure.lean`) and the results (`structure` in `results.json` and `evidence.json`). The kind of each
node and the containers and bases come from WebGME's core and are trusted.

## Pointers

Every pointer field is `Option` of the pointer's meta target. `Coe` lets a descendant be stored in the target type, and the target's fields come along. A pointer that would make a structure contain itself, including a pointer from a concept back to itself, holds an `_NodeId` instead of a value. A pointer with several target types is an inductive with one constructor per target.

WebGME has three pointer states: a target, **null** (the pointer is set but has no target; `getPointerPath` gives `null`) and **unset** (`undefined`). Null comes from setting a pointer to null, and from an instance overriding an inherited target. Deleting a target can leave null too: after `core.deleteNode` removes the ground of the Cauer filter, two connections read `dst` null (in a small unsaved test, deleting a target unset the pointer instead).

A field holds `some target` only when the target is inside the checked model: a value can only be embedded if it is defined in the file. It is `none` when the pointer is unset or null, when its target lies outside the model (in BlueROV, a GSN `ModelRef` points into the system models), and when the target's type is not one the META allows (WebGME's core lets a script set such a pointer). A pointer that holds an `_NodeId` keeps the id wherever the target is.

`_pointers : List (String × _NodeId)` on `FCO` records every pointer the node has with a target, by name and target id, wherever the target is. `_nullPointers : List String` records the names of the pointers set to null. An unset pointer is in neither.

- **Checked on every run.** Each pointer is written twice, as the typed field and in `_pointers`. The `_ptr_faithful_N` theorems, in blocks of 64 nodes, prove that the two agree: the field is `some t` exactly when `_pointers` has a target `t` that is in the checked model and of a type the META allows, and `none` otherwise. A pointer that holds an `_NodeId` must equal its `_pointers` entry. If Lean refuses one of these theorems, the generator made a mistake; the run reports a tool error and gives no verdict.

- **No required pointers.** WebGME has no pointer that must be set. A pointer's min and max come from the code it shares
  with sets and are never checked, and models leave such pointers unset (289 of 389 `ModelRef` nodes in BlueROV's
  assurance case). So no META rule is made from them. A user who needs a pointer set writes it as a constraint,
  `forall r in ModelRef: r->Ref != null`.

- **Target types.** A pointer whose target has a type the META does not allow is a META rule, reported as `c has its src pointing to an element of a type the META does not allow.` The rule looks the target up by id; a target outside the model is not known and passes:

  ```lean
  -- src of Connector points to a type the META allows.
  def _Connector_src_target (m : Connector) (resolve : _NodeId → Option _Type) : Bool :=
    (m._pointers.filter fun p => p.1 == "src").all fun p => match resolve p.2 with | some t => isA t .cConnectorEnd | none => true
  ```

  A set member of a type the set may not hold is not handled yet: the model does not compile, and every rule has no verdict.

- **`x->p != null`** in a constraint asks whether the pointer has a target, wherever the target is, so it is read from `_pointers`. A null pointer and an unset one both have no target, so `== null` is true for both. Through a second pointer (`x->p->q != null`), only targets inside the model are known, so the `Option` itself is tested.
- **`isSet(x->p)`** asks whether the pointer is set, to a target or to null; only an unset pointer is not. It reads `_pointers` and `_nullPointers`; through a second pointer (`isSet(x->p->q)`), only a target inside the model can be asked.

Reading through a pointer, `x->p.attr`, maps over the `Option` (`x.p.map fun _t => _t.attr`). A comparison with a plain value wraps that value in `some`, so `x->p.attr == "T"` is false when the target is unset or outside the model, and `!=` is true. Ordering (`<`, `<=`) through a pointer is refused. So is reading through a pointer that has
several target types or holds an `_NodeId`, because there is no value of one concept to read from.

A set is a `List` of its member type.

## Containment

Containment is one list of child ids on `FCO`. Every concept inherits that field through `extends`, so a long chain still has a single list. `_parent : Option _NodeId` is the id of this node's parent. An instance lists the child ids WebGME created for it. Those are new ids, not the ids stored on the concept definition.

`allowed` says which child types a concept may hold. The nearest declaration of a child type wins, walking the concept, then its bases, then its mixins. `isA` answers whether a node's created-as concept is that concept, a base, or a mixin. It looks the parent up in `ancestors`, which has one arm per concept listing that concept, its bases and its mixins; a match over every (concept, ancestor) pair does not compile for metamodels with hundreds of concepts. A mixin does not add an `extends` parent. `Coe` still follows the base only.

Each meta rule is one definition. The name says which concept and which rule. A short comment states the bound.

```lean
-- Every child of StateChart has a type StateChart may contain.
def _StateChart_child_type (m : StateChart) (resolve : _NodeId → Option _Type) : Bool :=
  childrenAllowed m.toFCO resolve

-- StateChart contains 1..2 Element.
def _StateChart_Element_child_cardinality (m : StateChart) (resolve : _NodeId → Option _Type) : Bool :=
  (let n := countOfType m._containment .cElement resolve; n ≥ 1 && n ≤ 2)

-- StateChart contains 1..10 children.
def _StateChart_child_cardinality (m : StateChart) : Bool :=
  (let n := m._containment.length; n ≥ 1 && n ≤ 10)
```

The last of those is the global containment bound: how many children the node may have, of any allowed type. A set has the same pair. `_Element_refs_member_cardinality` checks the length of `refs`. `_Element_refs_Element_member_cardinality` checks how many of those members are `Element`. An unset side (`-1` in WebGME) is left out of the definition, and a rule with neither side is not generated.

The model section defines `resolve` and proves every rule whose argument is that node's concept. `resolve` and the other lookups by id or number are balanced search trees, written as data (`_Tree`). As nested `if`s they would be copied whole by the kernel at each lookup, and memory then grows with the square of the model: a car's safety argument of 9,497 nodes passed 57 GB without an answer, and now takes 6 GB. What a lookup by id finds is compared with the node's own id, so a wrong tree can only miss a node, and a miss makes a proof fail rather than pass. `_Contained` is also built there, so a user constraint can still read the children as values. `e.parent` is `parentOf e.toFCO`.

## Constraints

A constraint from the dialect becomes a proposition about the scope concept, together with an
instance that makes it decidable. For each model, the check is one theorem proved by `decide`:

```lean
def EveryRequirementHasId (checked : Requirements_Model) : Prop :=
  (∀ r ∈ (_Contained.children (child := Requirement) checked), ((r).Id ≠ ""))

instance (checked : Requirements_Model) : Decidable (EveryRequirementHasId checked) := by
  unfold EveryRequirementHasId; infer_instance

theorem EveryRequirementHasId_holds : EveryRequirementHasId checkedModel := by decide
```

The theorem's statement is the constraint as a reader would state it, so nothing else needs to be
trusted about the check: `decide` evaluates the `Decidable` instance, and Lean's kernel checks the
resulting proof. When the constraint does not hold, Lean reports
``Tactic `decide` proved that the proposition EveryRequirementHasId checkedModel is false``.

The translation:

| Dialect | Lean |
| --- | --- |
| `forall x in T: body`, `… where cond:` | `∀ x ∈ children, body`, `∀ x ∈ children, cond → body` |
| `exists x in T: body`, `… where cond:` | `∃ x ∈ children, body`, `∃ x ∈ children, cond ∧ body` |
| `and`, `or`, `implies`, `not` | `∧`, `∨`, `→`, `¬` |
| `==`, `!=`, `<`, `<=`, `>`, `>=` on strings, integers and booleans | `=`, `≠`, `<`, `≤`, `>`, `≥` |
| `true`, `false` | `True`, `False` |
| `T` as a collection (the scope's direct `T` children) | `(_Contained.children (child := T) checked)` |
| `descendants(T)`: every `T` anywhere below the scope | `(_Descendants.descendants (node := T) checked)` |
| `unique(c, attr)` on a string, integer or boolean attribute | `List.Nodup (c.map fun e => e.attr)` |
| Anything else: node identity, `null` checks, `in`, `isEmpty`, floats | `(boolean expression) = true` |

The last row covers comparisons whose `==` is not Lean's `=`: nodes compare by `_id` through a
`BEq` instance, and `Float` has no decidable equality. Those stay boolean, stated as `= true`, so
they are decided the same way but read less naturally.

### Descendants

`forall x in T` ranges over the scope's direct children. Models often nest: in BlueROV the
requirements sit in requirement models inside requirement models, and the GSN nodes sit in GSN
models inside the assurance folder. `forall x in descendants(T)` ranges over every `T` at any
depth below the scope. `descendants(T)` is also a collection, as in `count(descendants(T))` or
`unique(descendants(T), attr)`.

The constraint reads it through a class, so the constraint module stays independent of the model:

```lean
class _Descendants (scope node : Type) where
  descendants : scope → List node

def RequirementIdsUnique (checked : Requirements_Model) [_Descendants Requirements_Model Requirement] : Prop :=
  (List.Nodup (((_Descendants.descendants (node := Requirement) checked)).map fun e => e.Id))
```

The model module supplies the instance. It numbers the nodes in the order it defines them and walks
containment by these small numbers.

```lean
def _kids : Nat → List Nat          -- each node's children, by number
def _fco : Nat → FCO                -- each node, by number
def _root : Nat := 0
def _depth : Nat := 3               -- levels below the root, plus one

theorem _kids_faithful : ∀ i ∈ List.range 73,
    ((_kids i).map fun j => (_fco j)._id) = (_fco i)._containment := by decide +kernel
theorem _descendants_complete : _layer _kids _depth _root = [] := by decide +kernel

instance : _Descendants Requirements_Model Requirement where
  descendants scope := if scope._id = checkedModel._id then
    ((_subtree _kids _depth _root).drop 1).filterMap «_nthRequirement» else []
```

The two theorems check the generator, so the walk adds nothing to trust. `_kids_faithful` proves
that the numbered child table lists exactly each node's `_containment`, in order. `_subtree` stops
after `_depth` levels, and `_descendants_complete` proves that no node sits at that level, so no
node below the scope is left out of a `forall`. If either fails, the diagnosis reports a
generator error, not a model error.

### Support

`supported(g, SupportedBy, Solution, SupportRef->Ref)` is stated with the library module
`WebGMELean.Argument`, which is written and proved once, for every model:

```lean
inductive Supported : Nat → Prop where
  | intro : a.Developed x → (∀ y, (x, y) ∈ a.arrows → Supported y) → Supported x

theorem supported_iff_bit (h : a.settled = true) : a.supportedSet.testBit x = true ↔ a.Supported x
theorem supported_iff : a.Supported x ↔
    (a.Developed x ∧ ∀ y, a.Reaches x y → a.Developed y) ∧
    (¬ a.Reaches x x ∧ ∀ y, a.Reaches x y → ¬ a.Reaches y y)
```

`supportedSet` is the procedure `decide` runs: one number with a bit for each supported item, grown in rounds until
nothing changes (`settled`, which `decide` checks too). The first theorem says it is right in both directions, so a
failed check is a fact about the model. If it were not settled, a slower procedure with its own theorem, `within_iff_supported`, would answer. The second says what a supported claim amounts to: nothing at
or below it is undeveloped, and nothing at or below it is on a circle.

The generated part turns the model into an `Argument`: one arrow per connection (`src` to `dst`) and
per reference, between node numbers. `_number_faithful_*` proves that every node is found under its
own number. An arrow whose end is missing or outside the scope leads to a number no node has, so the
claim it starts from is not supported. An arrow without a start is left out, as it supports nothing.

### Reaching and the other forms

`reachableStd(a, b, Flow, directed)` and `reachableBy(a, b, "next")` are stated with the library module `WebGMELean.Reach`, written and
proved once, for every model:

```lean
inductive Path : Nat → Nat → Prop where
  | direct : (x, y) ∈ g.arrows → Path x y
  | onward : (x, y) ∈ g.arrows → Path y z → Path x z

theorem reaches_iff : g.reaches x y = true ↔ g.Path x y
```

`reaches` is the procedure `decide` runs: it grows the set of items found from `x`, round by round, until a round adds nothing. The
theorem says it is right in both directions, so the rule's statement is about `Path`, and a broken rule is a fact about the model's
chains. The generated part makes the graph: one arrow per `Flow` from `src` to `dst` (and back, with `undirected`, by `Graph.both`), or
one per node whose pointer `next` is set. An arrow with an end outside the scope is left out.

The other forms become what Lean already has:

| Dialect | Lean |
| --- | --- |
| `connectedStd(a, b, Flow, directed)` | `∃ c ∈ descendants Flow, c.src = a ∧ c.dst = b`; with `undirected`, either way round |
| `pointingTo(x, Flow, "dst")` | `(descendants Flow).filter fun f => decide (f.dst = x)` |
| `all(x in C, r)`, `any(x in C, r)` | `∀ x ∈ C, r` and `∃ x ∈ C, r`, with `C` as a list |
| `x.siblings` | `(descendants FCO).filter fun n => n._parent == x._parent && n._id != x._id` |
| `x.children` in `all` or `any` | `(descendants FCO).filter fun n => n._parent == some x._id` |
| `x.parent` | `parentOf x`, an `Option _NodeId`: none for the scope |
| `csvToStrings(x.a)`, `isInt(x.a)`, `stringToInt(x.a)` | `WebGMELean.Text.csvToStrings x.a`, and so on (`lean/WebGMELean/Text.lean`) |
| `all(n in csvToStrings(x.a), r)` | `∀ n ∈ WebGMELean.Text.csvToStrings x.a, r`, with `n` a `String` |
| `all(x in f(...), r)`, for a function `f` of a theory that gives a list | `∀ x ∈ T.f ..., r` |
| `define f(p) = e`, then `f(a)` | `e` with `a` in place of `p`, before anything else; Lean never sees `f` |
| a function `f` of a theory `T` | `T.f`, with the checked element where the theory says `model` |

### Coverage

| Dialect | Lean |
| --- | --- |
| `descendants(T, m)`: every `T` below node `m` | `(_Below.below Scope (node := T) m._id)` |
| `one x in T: body` | `WebGMELean.ExactlyOne list fun x => body` |
| `x in y[Set]` where the set may hold several concepts | `x._id ∈ (y.Set.map fun e => e._id)` |

`forall a in A: exists p in P: ...` is `WebGMELean.Covered` as it stands, so the theorems in
`WebGMELean.Coverage` apply to it for every model:

```lean
theorem Covered.without_iff (covered : Covered items providers covers) (q) (a_in : a ∈ items) :
    (¬ ∃ p ∈ providers, p ≠ q ∧ covers a p) ↔ OnlyCover providers covers q a
```

Removing a provider leaves uncovered exactly what it alone covers. `Covered.of_or` does the same for a
rule with providers of two concepts. A constraint is a definition over any `checked` value of the scope
concept, so a consequence can be stated and proved for all of them, without a model. The common ones are
generated ([below](#for-every-model)). For others, see `theorems/coverage.lean` in nfm2027-bluerov.

## For every model

`X_holds : X checkedModel` is about one model. For each part of a constraint that has one of these
shapes, a second theorem is generated that is about every model of the metamodel:

| Part of the constraint | Theorem | What it says |
| --- | --- | --- |
| `exists p in P: ...`, also as one side of `or` | `X_without_P` | If one P is taken away, the items left with nothing are exactly those that it alone served |
| `supported(...)` | `X_means` | The rule holds exactly when every chain of support ends in evidence and none is a circle |
| | `X_withdrawn` | If some evidence is no longer accepted, the elements that lose support are exactly the supported ones that rest on it |
| `one p in P: ...` | `X_one_P` | There is such a P, and any two are the same |
| `unique(c, attr)` | `X_identifies` | Elements with the same value are the same element |

`forall`, `where`, `implies` and `and` around such a part are followed. Any other part, such as
`g.Id != ""`, gets no theorem: it already says all there is to say. For the rule
`InputsFed: forall i in descendants(Input): exists f in descendants(Flow): f->dst == i`:

```lean
theorem InputsFed_without_Flow (checked : Compound) [...] (rule : InputsFed checked)
    (i : Input) (_h0 : i ∈ inputs) (_removed : Flow) :
    (¬ ∃ f ∈ flows, f ≠ _removed ∧ f.dst is i) ↔
      (_removed.dst is i) ∧ ∀ f ∈ flows, f.dst is i → f = _removed :=
  WebGMELean.without_one (rule i _h0) _removed
```

`checked` is a variable, so the theorem names no model and its check does not grow with one. The proof
applies a theorem of the library, and Lean checks it like any other: a wrong statement or proof is
refused, never reported as proved. The theorems are in their own file, `General.lean`, apart from the
verdict. They are checked again only when the constraints or the library change, and reported with a
sentence in plain English, also in `evidence.json` under `general`. That sentence comes from a
template. Lean does not check that it says the same as the theorem.

Limits:
- The theorem starts from the rule. It says nothing about a model that breaks the rule, except for
  `X_means`, which holds in both directions when the rule is a plain `forall ...: supported(...)`.
  `X_withdrawn` does not need the rule, so it also holds in a model that breaks it.
- `X_withdrawn` assumes that no arrow starts at the withdrawn evidence, and says nothing about other edits.
- "Taken away" means left out of the list of P. What else a deletion in WebGME does is not stated.
- `X_one_P` assumes that the list of P has no repetition.

## Is the generated Lean what the rule says?

The proposition `X` is generated from the rule, so a mistake of the generator could make Lean check something else
than what the rule says. The translation check closes that gap one rule at a time
([research/translation-check/plan.md](../research/translation-check/plan.md)). For each rule, the generator also writes:

- `X_rule : WebGMELean.Rules.Rule`, the rule as data, made from the parsed rule alone. What it means is
  `WebGMELean.Rules.Holds`, defined once in `lean/WebGMELean/Rules.lean` over a raw model in WebGME's own terms.
- `X_faithful`, the facts about a raw model that the rule relies on: the same elements in each collection, the same
  attribute values, the same pointers, and for `supported(...)` the same links.
- `X_agrees : X_faithful ... → (X checked ↔ Holds ... X_rule)`, for every model. Its proof follows the shape of the rule
  and uses one lemma per construct (`lean/WebGMELean/RulesAgree.lean`). Lean checks it: a translation that says
  something else is refused, and the refusal names the construct.

- `X_parsed : WebGMELean.Parse.ruleOf _ruleText "X" _ruleRuns = some X_rule`: Lean reads the rule from the text of the
  rule set, `_ruleText`, which is the text as the user wrote it, and gets `X_rule`. `_ruleRuns` is what the language's
  theory declares about runs. `lean/WebGMELean/Parse.lean` reads as the JavaScript parser does: tokens, `and` before
  `or` before `implies`, `define` (arguments are read where they were written, so no variable of a body captures one),
  `connectedStd` as the `exists` it stands for, and `always`/`never`/`eventually` over the declared runs. So the
  JavaScript parser need not be trusted: a rule it read wrongly is refused here (Task 5).

These are in `Agree.lean`, which names no model, so it is checked again only when the constraints or the library
change. `evidence.json` holds the outcome per rule under `translation`: `proved` (both `X_agrees` and `X_parsed`), `failed` (a generator error,
with which of the two Lean refused), or
`not covered`, with the form that is not covered yet. Covered now: `forall`, `exists`, `one`, `where`, `and`, `or`,
`not`, `implies`, `==` and `!=` on attributes, elements, pointers (also pointers to several concepts) and parents, `<`,
`<=`, `>` and `>=` on whole numbers, `null`, `isSet`, `x in y[Set]`, `x in y.children`, `x in y.siblings`, `T`,
`descendants(T)`, `descendants(T, x)`, `x.parent`, `all` and `any` over `x.children`, `x.siblings` and
`csvToStrings(...)`, `isInt`, `stringToInt`, `unique`, `supported`, and `always`, `never` and `eventually` over discrete
runs, with every setting of `progress` and `loops` ([always.md](always.md#which-runs-count)). A variable of the rule's
meaning holds an element or, over `csvToStrings(...)`, a text. `x.parent` is the element of the checked part that lists
`x` among its children (`_raw` records it for every node), `x.siblings` the other children of that element. Not covered:
a function of a theory (its Lean is the server's), `count`, `isEmpty`, `pointingTo`, sets as collections of `all`/`any`,
`reachableStd`, `reachableBy`, reading through a pointer, decimals compared with `<`, and `always` over continuous runs.
`one` means exactly one element meets the condition; `x in y[Set]` means `x` is among the members WebGME lists for the
set (`model.json` `sets`, which `_raw` also holds). For runs, the facts are that the start, step and state elements are
the same nodes, and that each step leads between the same nodes and is forced or not alike; what a run is, and which
runs count, is in `lean/WebGMELean/Runs.lean`.

After the check, the facts of `X_faithful` are also proved for the model at hand (Task 3), so the verdict becomes a
statement about the model as WebGME reports it:

- `_raw` is that model as a plain table, written from the described nodes (`model.json`) with WebGME's own names of
  concepts, attributes and pointers, and `_rawMeta` the metamodel in the same terms. Nothing in them is read from the
  generated structures.
- `X_faithful_raw` proves each fact for `_raw`, by a check that the kernel runs over the elements
  (`lean/WebGMELean/RulesFacts.lean`: lists are compared in order, else sorted; values by `Val.ident`).
- `X_holds_by_meaning : Holds _rawMeta _raw ... X_rule`, from `X_agrees`, `X_faithful_raw` and the verdict `X_holds`; for a
  broken rule, `X_broken_by_meaning : ¬ Holds ...` from `X_broken`.
- `X_holds_from_text : ∀ r, Parse.ruleOf _ruleText "X" _ruleRuns = some r → Holds _rawMeta _raw ... r` (or `¬ Holds` for a
  broken rule), from `X_parsed`. Its statement names only the text of the rule set, the raw model and `Rules.lean`: it is
  the verdict about the rule as written, in the model as WebGME reports it.

These are in `Meaning.lean`, which imports the checked model: `Check.lean` when it had no errors, else `Verdict.lean`,
where every verdict is a theorem (the plugin keeps the one it checked as a module, with `lean -o`). `evidence.json`
holds the outcome per rule under `meaning`: `proved`, with the theorem (`X_holds_from_text` when Lean read the rule from
the text, `fromText: true`); `failed`, naming the facts Lean did not accept
(the raw model and the generated one differ there, which is a generator error); `not covered`; or `not checked`, when
there was no verdict theorem to start from. A rule about continuous runs rests on its theory, whose equations are the
expert's and stay trusted; what the theory can read is checked instead: `X_reads` states that for the scope and each
concept in the theory's `reads`, the elements are the same nodes and each has the same attributes, pointers and parent
as in `_raw`, and `X_reads_raw` proves it for the model. Its outcome is `inputs proved` or `inputs failed`. The verdict itself does not depend on this step, and the option
"Derive verdicts from the rules' meaning" (`byMeaning`) turns it off.

With the option "Read the model twice" (`compareReading`, off by default), the plugin also reads the model from the
project as WebGME exports it (`storageUtils.getProjectJson`), with a second reader that does not use WebGME's core
(`src/common/rawProject.js`, Task 4): it follows the stored objects, relations kept at ancestors, inheritance from
bases (including relations inside an instance), and sets, as WebGME stores them. If the two readings differ in any
node's GUID, concept, attributes, pointers, sets or children, no verdict is given and the error names the first
differences. `evidence.json` records `reading` (nodes compared, seconds); null when the option is off. Exporting a
large project takes time (about 30 s for the self-driving car project), hence the option.

The generator writes `_ruleText` and the raw model from what it is handed. A change made to its input before or at its
start would reach every later step alike, and the steps above would agree with each other about the wrong text or model.
So the plugin keeps copies of the text and of the nodes it read, and compares them with the generated files before Lean is
run (`givenDiffers`): `_ruleText` must be the text, and the raw model must be what the nodes give (with Constraints only,
the nodes the rules read). If not, no verdict is given. This found nothing on our models; it was added after two planted
mistakes of that kind (X01, X02 in nfm2027-bluerov's `experiments/generator-mistakes`) went unnoticed.

What is still trusted: WebGME's export and storage format, as the second reader reads it (a test, not a proof), the
containers, bases and kinds of nodes that the structure check is given, that
`_ruleText` is the text the user stored (the plugin compares it with the rule set it read), `Parse.lean` as the reading
of the rule language's syntax, `Rules.lean` and `Runs.lean` as the definition of what a rule means, `Metamodel.lean` and
`Regex.lean` as the definition of what the META requires (see below) together with the META as WebGME's core reports
it, and for continuous
runs the theory's equations. Decimal attributes are compared exactly: a `Float` is a value with decidable equality in Lean's
logic, so the kernel decides such facts.

## What the META rules mean

The META verdicts are proved from a definition of what WebGME's META requires, `lean/WebGMELean/Metamodel.lean`: it
says in Lean what WebGME's own META check (`checkNode`, webgme-engine `src/common/core/users/metarules.js`) reports
for a node. For each node of the checked part, `violations` gives the list of what is wrong:

- **pointers** the concept does not have, targets of no allowed concept (a pointer declared without targets allows
  none), and per target more or fewer than its bounds;
- **sets** that are not sets, aspects or crosscuts of the node, members of no allowed concept, bounds per target;
- **children** of no allowed concept, bounds per target;
- **attributes** the concept does not have, read-only ones with a value of the node's own, and invalid values: not in
  the enum, not of the type, out of `min`/`max`, or a string that does not match the regular expression.

As in `checkNode`, the bounds on all children together, and on all members of a set, are not checked; neither is the
root, nor a library root. Numbers are read as JavaScript's `parseInt` and `parseFloat` read text and compared exactly.
Regular expressions are read and matched by `lean/WebGMELean/Regex.lean` (characters, escapes, classes, groups,
alternation, quantifiers, anchors, `\b`); a pattern with back-references or lookaround is reported as not covered, and
that element's META verdict is unknown. On 918 pattern and text pairs, Lean's answers are proved equal to
JavaScript's.

What a concept requires is taken as WebGME's core reports it (`getJsonMeta`: its own rules, its bases' and its
mixins', joined as WebGME joins them), with each concept's base and mixins; which concepts a node is (bases and
mixins) is worked out in Lean. The plugin reads this with `metaLanguage.readMetaRules`, and per node the facts
`checkNode` also reads (`nodeMetaFacts`: own attribute values, crosscuts, whether it is in the META); for the nodes
that pointers and sets lead to outside the checked part, their concept.

The plugin writes `Generated/MetaFacts.lean` (the tables), finds each node's violations by evaluation
(`Generated/MetaEval.lean`, not a proof), and then states exactly those in `Generated/Meta.lean`, one theorem per node:
`_meta_<node> : violations … <node> = [...] := by decide +kernel`. These are the META verdicts: kind `meta` among the
theorems of `evidence.json`, `proved` (no violation) or `failed` with the violations named, and claims of the recheck
folder. The META rules in the generated `Domain.lean` are no longer used for verdicts.

`test/plugins/CheckWithLean/meta.spec.js` builds a project with every kind of rule and a model that breaks each, and
compares with WebGME's check element by element; nfm2027-bluerov's `check-seeds` does the same on every example. Both
agree.

## Checking constraints only

With CheckWithLean's `constraintsOnly`, Lean gets only the nodes the constraints can read: every node of
a concept they name, whatever those point at or hold in sets (and so on), and the nodes they all sit in.
META rules are not stated, since they are about every node. This makes large scopes feasible: for the
BlueROV modeling view, 112 of 3,681 nodes. It also means that an edit elsewhere leaves the Lean input
unchanged, so an earlier result is reused.

What is left out is chosen by the generator, and Lean does not check that choice. It is part of what is
trusted, like the node values themselves. Rules that read `.children` are refused in this mode. The tests
check the choice by verdicts: the tutorial rules (`test/plugins/CheckWithLean/docs.spec.js`), and in the paper's
case studies the models small enough to check whole, give the same verdicts with and without it.

## What a result says

"Failed" alone does not say what is at fault, so each rule gets one of these labels (`src/common/verdicts.js`),
the same in the Constraint Manager and on the evidence page:

| Label | What happened | What to look at |
| --- | --- | --- |
| Holds | Lean proved the check theorem, `X checkedModel` | |
| Broken at *n* elements | Lean worked the rule out as false for this model | the model |
| Always holds, Not shown | for rules about behavior, see [always.md](always.md) | |
| Not a valid rule | the rule cannot be put into Lean, or Lean refuses it; the other rules are then not checked | the rule |
| No verdict | Lean did not settle it, or did not finish | the size of the model, or the rule's form |

Under each rule stands what it means for every model ([above](#for-every-model)). If Lean does not accept such a
generated theorem, that is a **tool error**, and the result for this model stands.

A *constraint* is the rule that a person writes. The *check theorem* (this model satisfies it) and the *general
theorem* (what it amounts to in any model) are both generated from it, so they have no place of their own to keep
up to date. The run record holds the same per rule in `results.json`.

## The proof of a broken rule

`theorem X_holds … := by decide` ends in an error when the rule is broken: Lean has worked out that it is false, but nothing is
kept. So after a check that finds something broken, Lean runs once more on `Verdict.lean`, the same model with theorems that are true:

| Theorem | Says |
| --- | --- |
| `X_holds` | this model satisfies X |
| `X_broken` | this model does not satisfy X (`¬ X checkedModel`) |
| `X_broken_at` | the elements that break X are exactly these; for `supported`, that support breaks off at each of these, and that every element without support rests on one of them |

Lean accepts the whole file without an error, so one file holds every verdict, the rules of the META included. Anyone can check it again.
`exists` and `count` have no `X_broken_at`, since no single element is at fault.

- For `supported`, the places named are where the support breaks off, not every element above them. Support breaks off at an element
  without support if nothing real below it lacks support (`BreaksAt`), or if it is on a circle. The theorem says that this is so for each place named,
  and that no element is left unexplained: each one the rule asks about is supported, or is one of these places, or rests on one.
  `mem_faults` in `WebGMELean.Argument` says, for every model, that the list the check prints is exact.
- The second run has its own limit of 5 minutes. If it ends early, the verdict stands and the record says that the proof is missing
  (`proofError`; `refutedBy` and `locatedBy` name what was accepted).
- It takes about as long as the check. On an argument of 9,497 elements it took 82 s after a check of 47 s.

## When Lean cannot settle a constraint

`decide` either proves a constraint, or reports that it "proved that the proposition is false", or
stops for another reason, such as its recursion limit. Only the second means that the model breaks
the constraint. The third is reported as "Lean could not settle …", and is never recorded as a
verdict.

## Changing the version of Lean

`lean/lean-toolchain` names it. The tests do not see everything, so compare the verdicts on a large real model
before and after. Moving from 4.12.0 to 4.37.0 (December 2026), all tests passed while a check of 1,434 nodes went wrong in two ways:

- Lean stops after 100 errors by default, and a check expects one error per broken rule. The check now runs with
  `-DmaxErrors=0`, and a log that shows such a stop gives no verdict.
- The default work limit (`maxHeartbeats`) ended the largest constraint without a verdict. It is off in `Check.lean`; the run has
  its own time limit.

Lean also names some errors now, as in `error(lean.invalidField):`, and `leanErrors` reads both forms. Constraint theorems still use no
axioms. The META rule theorems, which used none under 4.12.0, now list Lean's three standard axioms, because of how the new version compiles `match`.
