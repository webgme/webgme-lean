# Plan: let Lean check the WebGME-to-Lean translation

Adjusted 2026-12-22 from [spec-original.md](spec-original.md) to the code as of webgme-lean e831951
(runs, `always`/`never`/`eventually`, theories per project kind). The goals, the order of the tasks and
the limits of the claim are unchanged. What changed is listed under each task as **Now**.

## Goal

Every run contains Lean theorems saying that each generated rule means what the rule text says and
that the generated model matches the data read from WebGME. If such a theorem fails, the run reports
a tool error and gives no verdict. A rule whose form is not covered yet reports "translation not
checked"; it is never skipped silently.

**What stays trusted.** Reading the project from WebGME, the choice of nodes in "Constraints only",
the rule parser (until Task 5), our definition of what a rule means, and the theory files named with
`uses`. `X_agrees` holds for every model, but only for that one rule. It does not prove the generator
correct for all rules; never describe it that way.

## Name

"WGL" was a working name. The candidates are WRL ("WebGME rule language") and WGR ("WebGME rules");
not decided yet. To keep the choice open, the code does not carry the shorthand:

- Lean module `lean/WebGMELean/Rules.lean`, namespace `WebGMELean.Rules` (`Rules.Rule`, `Rules.Holds`).
- Generated names: `X_rule`, `X_agrees`, `X_holds_by_meaning`, `X_broken_by_meaning`.
- Docs say "the rule language" until a name is chosen; then one search-and-replace in prose.

The prototype keeps `WGL` as a record of where this started.

## What already exists

The generator already proves several things about its own output each run (`GENERATOR_CHECKS` in
`src/common/leanCheck.js`):

- `_kids_faithful_N`: containment agrees with `_parent`, in blocks of 64 nodes.
- `_number_faithful_N`: the numbering used by search trees agrees with the ids.
- `_descendants_complete`: `_depth` levels of `descendants` reach every node.
- Search trees (`_Tree`) for lookups by id.
- The axiom check (`#print axioms`) on every theorem.

Other pieces the plan builds on:

- `WebGMELean.Argument.Supported` (what `supported` means) and `WebGMELean.Reach.Path` (what
  `reachableStd`/`reachableBy`/`connectedStd` mean), both in `lean/WebGMELean/`.
- `General.lean`, compiled once per rule set and metamodel and cached; the `R_means` theorems live
  there already, so `X_agrees` fits there.
- `define` is expanded by the parser before translation, so it needs no coverage of its own.
- Runs rules are rewritten before translation (`applyRuns`) into their own form (`k: 'runs'`), generated as
  `Runs.Always`/`Runs.Eventually` (`lean/WebGMELean/Runs.lean`) and covered as `Rule.always`/`Rule.eventually`
  (2026-12-23; before, they became `reachableStd` and `supported … where`).
- Rules a language cannot show (no runs declared, no law for `eventually`) become **Not shown**
  before translation. They get no `X_agrees` and keep reporting Not shown.

## Task 0. Check pointers inside the generated model (first)

Each pointer is written twice: as a typed field and as an id in `_pointers`. Generate
`_ptr_faithful_N` theorems, in blocks like `_kids_faithful_N`, that the two agree for every node.

**Now.** A WebGME pointer is in one of three states (`core.getPointerPath`, checked 2026-12-22):

| State | `getPointerPath` | Listed by `getPointerNames` | How it arises |
|---|---|---|---|
| target | the target's path | yes | `setPointer(n, p, t)` |
| null | `null` | yes | `setPointer(n, p, null)`; an instance can override an inherited target with null |
| unset | `undefined` | no | never set, or `deletePointer` |

Deleting a target can leave either: in a small unsaved test it unset the pointer, but in our Cauer
data `core.deleteNode` on the ground left two connections with `dst` null. So null is not always
deliberate. It cannot break a META rule (null has no type) but can break other rules.

**Done (2026-12-22).** Before, the reader kept `null` but the generator dropped it from `_pointers`,
so null read exactly like unset everywhere (checked: every reader of `node.pointers`; a test now pins
that the generated Lean for null and for unset differ only in the new field). Now:

- `_nullPointers : List String := []` on `FCO` names the pointers set to null; `_pointers` keeps only
  pointers with a target (unchanged, so no existing reader changed);
- `x->p == null` keeps its meaning, "has no target", for null and unset alike; no verdict changes;
- new `isSet(x->p)`: set, to a target or to null;
- `_ptr_faithful_N` theorems, per (concept, pointer) in blocks of 64 nodes: typed field = `some t`
  exactly when `_pointers` has `t`, `t` resolves in the checked model and `isA` one of the META's
  target types; otherwise `none`. Id-holding pointers equal their `_pointers` entry;
- a failed generator self-check (`_kids_faithful`, `_number_faithful`, `_descendants_complete`,
  `_ptr_faithful`) is now a tool error with no verdict, as the Goal asks.

**Out of scope** is a choice of ours, not WebGME's: a check reads only the part of the project under
scrutiny, so a target outside it is known to exist (it is in `_pointers`) but is not read further.

This pins down the encoding that `Holds` (Task 1) must follow.

**Measured (2026-12-23, `scripts/results.js` in the paper repo):** every verdict unchanged. Car (9,497
elements): check 47.2 → 48.8 s, proof 82.0 → 87.5 s (+7 %), within the 2 and 5 minute limits.

## Task 1. Define the rule language in Lean

`lean/WebGMELean/Rules.lean`: syntax (`Rule`, `Term`, `Coll`), a raw model (`Query → Val`) and the
meaning (`Holds`). Start from `prototype/WGL.lean`.

`Holds` follows the documented rules for unset pointers and targets outside the scope (Task 0's
contract). `supported` is defined by `Argument.Supported`; the prototype's fuel-bounded version is too
slow.

**Now.** Coverage in waves; each wave is usable on its own:

| Wave | Forms |
|---|---|
| 1 | `forall`, `exists`, `where`, `and`, `or`, `not`, `implies`, `==`, `!=`, attributes, pointers, `null`, `isSet`, `T`, `descendants(T)`, `supported` |
| 2 | `unique`, `one`, `count`, `<`, `<=`, sets, `all`/`any`, `children`, `siblings`, `pointingTo` |
| 3 | `reachableStd`, `reachableBy`, `connectedStd` (by `Reach.Path`); with these and `supported … where`, discrete runs are covered |
| not planned | theory functions and continuous `always` (they rest on theory files, which stay trusted); these report "translation not checked" |

**Done, wave 1 (2026-12-23).** `lean/WebGMELean/Rules.lean`; worked examples in
`test/common/lean/RulesExamples.lean`, compiled by `test/common/rules.spec.js` (18 theorems, standard
axioms only). Decisions taken there:

- **Raw model.** `Model := Query → Val` with `chain n` (concept, then bases; empty = outside the checked
  part), `kids n`, `attr n a`, `ptr n p`, keyed by WebGME's names. Node ids are the numbers the generated
  model already gives paths, so Task 3 needs no second numbering.
- **Metamodel facts** sit apart, in `Meta`: `isA` (bases and mixins, as META rules read it), `targets`
  of a pointer, and the `default` of an attribute.
- **Collections** use the base chain only (not mixins), as the generator's `isSubtype` does.
- **Pointers.** `noTarget` (`x->p == null`) and `isSet` ask the raw pointer state; reading through a
  pointer gives a value only for a target in the checked part and of an allowed type, else none.
- **Numbers** are read as WebGME's floats, the same `Float` the typed model holds, so `==` needs no
  conversion; an integer and a float compare by the integer's `Float`. (Lean 4.37 decides `Float`
  equality in the kernel.)
- **Variables** are de Bruijn indices, the scope last: `Holds d raw [checked._id] X_rule` as specified.
- **`supported`**, with or without a reference (`R->p`, as both case studies use), builds an `Argument` over node ids; the generated one numbers nodes first. Task 2
  needs one lemma: `Supported` is unchanged by a one-to-one renumbering (`_number_faithful` gives
  one-to-one).
- `all_where` / `any_where`: `where` is a filter, which is how the generated Lean writes it.

**Known gap for Task 2.** A pointer that holds ids (it can lead back to its owner) keeps a target outside
the checked part in the generated model, while `Holds` reads no value there. They differ only when two
such pointers with different outside targets are compared with each other; such a rule reports
"translation not checked" until the generator or `Holds` changes.

## Task 2. Prove each generated rule

In `buildProgram`, also write each rule as data, `X_rule : Rules.Rule`, from the parsed rule, in a
separate function that does not call `translateProp`. Generate `Faithful raw d checked` (same
elements, attributes, pointers and containment, for everything the rules read) and, in `General.lean`:

```lean
theorem X_agrees (f : Faithful raw d checked) :
    X checked ↔ Rules.Holds d raw [checked._id] X_rule
```

`d` is the generator's `_depth`, which `_descendants_complete` already proves is enough.

**Now.** The prototype's proof is a single `simp`, which will not carry nested quantifiers, `where`,
pointer chains and `supported`. Instead:

- prove one agreement lemma per construct, once, in `Rules.lean` (for example: a typed `forall` over
  `desc T` agrees with `Coll.desc T` under `Faithful`);
- have the generator emit the proof term in the same shape as the rule tree, using those lemmas.

A failure then names the construct that failed, and adding a form means adding one lemma.

**Exit test before Task 3:** the generated proof succeeds for every covered rule in
`docs/constraint-tutorial.md`, `examples/statechart/constraints.wgl` and both case studies (BlueROV2
and the car), plus the Modelica rules of the paper. If many fail, change the design instead of adding
special cases.

**Done, first wave (2026-12-23).** As planned, with these choices:

- `X_faithful` is per rule, not one `Faithful` for the model: a structure whose fields are exactly the facts
  the proof uses. Each collection: `SameNodes (childrenOf/descendantsOf raw T n) (typed list ids)`, by
  members, because the generated `T` lists children by host type, not in the model's order. Each value
  read: `attrOf raw x a = .str x.a`, `target raw x p = Val.opt (x.p.map ...)`, `hasTarget`, `setPtr`.
  A fact is quantified only over the variables its collection depends on, so a fact about the scope's
  `T` is stated once, not once per element of an outer quantifier. The facts are hypotheses, so their
  wording is not trusted: Task 3 proves them, and only `raw`, `X_rule` and `Holds` are left in the claim.
- `X_agrees` names no model and is in its own module, `Agree.lean` (checked like `General.lean`, cached
  on the constraints and the library). `evidence.json` reports `translation` per rule: `proved`,
  `failed` (a generator error), or `not covered` with the form.
- The lemmas are in `lean/WebGMELean/RulesAgree.lean` (about 40, one per construct, plus the encodings of
  each Lean type as a `Val` with the laws that relate `=` and `==` to `Val.same`). The generator's
  `agreeProof` follows `translateProp` case by case; `ruleData` reads only the parsed rule.
- `supported`: the generated argument numbers nodes with `_Numbered.number`. `Links.supported_renumber`
  (in `Rules.lean`) proves that a one-to-one numbering, with a number no node has for "nowhere", keeps
  support. One-to-one comes from a fact with an inverse, `inv` (a parameter of `X_faithful`; Task 3
  passes `fun i => (_fco i)._id.key`), so it is linear, not quadratic.
- **Correction to Task 1.** `Rules.lean` dropped a link whose `dst` is null, unset or outside the checked
  part. The generator, as documented in docs/lean-encoding.md, keeps it as a link to nowhere, so its
  source is not supported. `Rules.lean` now reads it the same way (`Links`, with `Option` ends); the
  same holds for a reference whose target is missing. Worked examples `danglingLink`, `outsideLink`.
- `unique(c, a)` is now in `Rule`.

Covered: `forall`, `exists`, `where`, `and`, `or`, `not`, `implies`, `true`/`false`, `==`/`!=` on
string, integer and Boolean attributes, on elements, and between a pointer and an element (both the
`==` and the by-id forms), pointer-to-pointer `==` (also for pointers that hold ids), `== null`,
`isSet`, a Boolean attribute alone, `T`, `descendants(T)`, `descendants(T, x)`, `unique`, `supported`
with and without a reference. Not yet: `one`, sets and `in`, `pointingTo`, `.siblings`, `.children`,
`.parent`, `count`/`isEmpty`, `<`/`>`, `reachable`/`connected` helpers, reading through a pointer
(`x->p.a`, `x->p->q`), a decimal compared with an integer, `always`/`never`/`eventually`.

Later (Dec 28, 2026): covered also `.parent` (as a value, compared by ids or with another parent), `all`/`any` over
`.children`, `.siblings` and `csvToStrings(...)`, `in` children or siblings, `<`/`<=`/`>`/`>=` on integers, and the text
functions `isInt` and `stringToInt`. For that, a variable of `Rules.lean` holds a `Val` (`.node n`, or `.str s` over a list
of texts) instead of a node id, and `RawNode` has the node's parent. Existing rules keep their meaning: their variables
hold `.node n` where they held `n`. Still not covered: `count`/`isEmpty`, `pointingTo`, sets in `all`/`any`, the
`reachable` helpers, reading through a pointer, a decimal with `<`, functions of a theory, continuous runs.

Tests: `test/common/agree.spec.js` (the statechart example: 9 of 16 rules proved, the rest not covered
with reasons; a GSN-like fixture with `supported` with and without a reference, `unique`, `isSet`,
`null`, `where`; two planted mistakes, a comparison turned round and links followed backwards, are
refused), and the tutorial rules through the plugin (`docs.spec.js`: none fails).

**Exit test (2026-12-23), `node scripts/results.js` in the paper repo:** no rule failed. Proved: 20
rule-file entries, among them `GoalsSupported` (BlueROV2 and the car), all `gsn-ids` and requirement
rules, all signal-flow rules, all four circuit rules, and three of five rules on the standard library.
Not covered: the three coverage rules (`one`, `in` on sets), the `always` rules, and `OneDriver` and
`InputsDriven` on the standard library, whose `dst` may point to several concepts. Verdicts and times
unchanged. Next forms, by need in the paper: pointers to several concepts, then `one` and sets.

## Task 3. Prove each generated model (with Task 4)

Write the described nodes (`model.json`) to Lean as a plain table, `raw`, in search trees like
`_Tree`. Its keys are WebGME's own names for concepts, attributes and pointers, never names derived
from the generated Lean, so one naming bug cannot affect both sides unnoticed. Prove
`Faithful raw _depth checkedModel` by `decide +kernel` in blocks of 64 nodes. From `X_agrees` and
this, derive `X_holds_by_meaning` or `X_broken_by_meaning` and report these as the verdict.

**Now.** Budget: the car (9,497 elements) took 47 s to check and 82 s to prove as last measured
(`notes/Results.md` in the paper repo), against limits of 2 and 5 minutes. `Faithful` is work of the
same kind as `_kids_faithful`; measure on the car before committing to it for every run.

**Done, first wave (2026-12-23).** As planned, with these choices:

- `_raw` is a `_Tree` of `Rules.RawNode` (concept chain, children, attributes, pointers, by WebGME's names) written
  from the described nodes; `_rawMeta` the same for the concepts that nodes have. `lean/WebGMELean/RulesFacts.lean`
  holds the table and the checks.
- Each fact of `X_faithful` is proved by one `decide +kernel` over the whole list, not in blocks of 64: the checks are
  linear. Collections are compared as lists first (`sameCheck`), so `Rules.below` now walks parent first, as the
  generated `_subtree` does; the nodes are the same, so no rule changes meaning. Sorting is the fallback (children of a
  concept with subconcepts come by host type). A quadratic check, and sorting with fuel, took 38 GB at 2,000 to
  10,000 nodes in the kernel; they are not used. Values: `Val.ident` (no decidable equality on `Float`, so a fact
  about a decimal stays unproved and the rule reports `failed`).
- `Meaning.lean` imports the checked model instead of checking it again: the plugin compiles `Check.lean` (or,
  when something is broken, `Verdict.lean`) with `lean -o`; Lean writes the module only when the file has no errors.
  It proves `X_faithful_raw`, then `X_holds_by_meaning` or `X_broken_by_meaning`. `evidence.json` has `meaning` per rule
  and `meaningSeconds`; the run record keeps `Meaning.lean` and `meaning.log`. Option `byMeaning` (on by default) turns
  it off; it runs after the verdict, with a time limit of its own (5 minutes).
- Also fixed: reading `#print axioms` now joins the lines Lean wraps (`axiomsOf`), also for `translation`. It changed
  no reported result.

Tests: `test/common/agree.spec.js` (the statechart example, all covered rules; a safety argument with `supported`
holding and broken; planted differences between the raw model and the generated one, an attribute, a redirected
pointer and a dropped node, are each refused), and the tutorial rules through the plugin (`docs.spec.js`: rules that
hold and rules that are broken).

**Second wave of forms (2026-12-23, after Task 3).** Tamas set the order: forms first, then Task 4, speed last.
Added to `Rule`: `one c w b` (exactly one element of `c` meets `w` and `b`, said without counting a list) and
`inSet t s set` (`t` is among the members of `set` of `s`, as WebGME lists them; `Query.set` and `RawNode.sets` in
the raw model, no filter by member type, since the generated sets hold every member too). Lemmas `ag_one` (needs the
list without repetitions, a `nodupCheck` fact), `ag_mem` (`x._id ∈ ids`) and `ag_memb` (`contains`). A pointer to
several concepts reads as the generated `_A_B_Ref` sum, which compares by id, so the existing lemmas apply. Worked
examples in `test/common/lean/RulesExamples.lean`; a fixture in `agree.spec.js` with `one` (with and without
`where`), the three generated forms of `in`, and a pointer to two concepts, holding and broken, and a planted extra set
member, refused. The examples test now also joins wrapped axiom lines. On the paper's case studies: the three
coverage rules (BlueROV2 and the car) and `OneDriver`/`InputsDriven` on all 21 standard models are proved, translation
and meaning, about 1 s each. Not covered now: only the `always` rules.

**Measured (2026-12-23), `node scripts/results.js` in the paper repo:** 89 verdicts derived from the meaning, none
failed, the other 50 not covered. Verdicts and check times unchanged. Extra time: under 7 s on BlueROV2 and the
standard library, 121 s on the car (check 49 s, proof of broken 96 s); the whole script 13:24 instead of 8:35, peak
12.4 GB as before. Next for the car: the time goes to importing and elaborating the model and the raw table; measure
before optimizing.

## Task 4. Check the reading of WebGME

Task 3 depends on this: without an independent reader, a mistake in `model.json` would reach both
sides. Write a second, small reader that takes nodes straight from the exported project JSON, without
the code that builds `model.json`; compare both tables and stop with a tool error if they differ. This
is a test, not a proof.

Also cover "Constraints only": run a set of rules and models with and without it and require the same
verdicts.

**Now.** Exporting is a separate WebGME code path (that is the point) but it costs time on large
projects. Run the comparison in the test suite and for the evidence store; on interactive checks make
it an option.

**Done (2026-12-23).** `src/common/rawProject.js` reads the export (`storageUtils.getProjectJson`, the
`project.json` of a `.webgmex`) without WebGME's core: data objects by hash, relations kept at
ancestors (and their shards), inheritance from `base` (inherited children, attributes, pointer names,
relations inside an instance translated to the instance, as `coretype` does), sets (`_sets`, members by
`member`; `_mixins` is not a set), `_nullptr` as null, META nodes from the root's `MetaAspectSet`. It
describes nodes as `model.json` does; `compare` lists differences (children and members as sets).
Plugin option `compareReading` (off by default): no verdict when the readings differ; evidence
`reading`. Checked against WebGME's core on every seed of the paper (StateChart, SignalFlow,
ActivePanels, BlueROV2, the Modelica library, the standard examples, the car, pipeline, keras,
DeepForge, ROSMOD, SEAM): the same everywhere, after leaving out `_mixins`. Tests
(`test/plugins/rawProject.spec.js`): a project with an instance whose inner pointer must lead inside
it, null pointers, sets and an instance of an instance reads the same; a changed attribute, a
redirected pointer and a dropped node in the export are each found. Constraints only: the tutorial
rules it accepts give the same verdicts with and without it (`docs.spec.js`); `results.js` in the
paper repo runs the second reading on every model and checks whole the models of up to 5,000
elements that it checks with Constraints only. Cost: export 10 s on BlueROV2, 28 s on the car
project (all of it is exported, though 218 nodes are compared); the second reading itself is under
0.2 s.

## Runs (2026-12-23, before Task 5)

Decided with Tamas: `always`/`never`/`eventually` range over the runs a language's theory declares, with two settings
of which runs count, and both levels of checking for continuous runs.

**Done.** `lean/WebGMELean/Runs.lean` defines a run (states, a start, steps, where it may stop, whether it goes on
forever) and `Always`/`Eventually` over all runs, with `progress` (`events`, `forced`, `steps N`) and `loops` (`kept`,
`fair`, `dropped`). For every graph of steps it proves a computable description for each setting; `fair` needed the
construction of a fair run in any finite graph (a closed walk through a bottom component that takes every step out of
it). `alwaysB_iff`/`eventuallyB_iff` prove the procedures right, by one fixpoint argument (`Op.fix`). `Rules.lean` has
`RunsDecl`, `Rule.always`, `Rule.eventually` over the raw model (`runGraph`: steps whose `src` and `dst` lead into the
checked part; forced by an attribute value). `RulesAgree.lean`: `ag_always`, `ag_eventually`, from congruence of runs
in the steps, forced steps and starts. The generator writes the rules with `Runs.Always`/`Runs.Eventually` over node keys
(`_runEdge`), the facts, the named places (`alwaysAt`, `escapesAt`), `R_means` per setting, and for `loops: dropped` a
condition that some run ends from every start (Not shown otherwise). With the default settings verdicts and named
places are unchanged (`runs.spec.js`). Continuous runs, second level: `X_reads` facts, proved as `X_reads_raw` in the
meaning step, pin down what the theory can read (outcome `inputs proved`). `Val.ident` now compares `Float`s, so facts
about decimal attributes are proved. Tests: `runs.spec.js` (every setting end to end, errors), `agree.spec.js` (every
setting, translation and meaning, a swapped step and a changed raw step refused), `always.spec.js` (inputs proved, a
changed raw value refused), worked examples in `RulesExamples.lean`.

## Task 5. Parse the rule text in Lean

A parser in Lean, with `parse "<rule text>" = some X_rule` proved per rule. The JavaScript parser is
then no longer trusted.

**Done (2026-12-23).** `lean/WebGMELean/Parse.lean` (about 560 lines, Lean core only): tokens as
`constraintCheck.js` reads them (`//` comments, `«»` names, `\` in strings, numbers with points),
recursive descent with the same precedence and the same contextual words (`one`, `uses`, `always`,
`never`, `eventually` stay names elsewhere), and the reading into `Rules.Rule` that `ruleData` does,
including what happens before it: `define` expansion, `connectedStd` as an `exists`, and runs. Variables
are levels, turned into positions where they are read, and an argument of a define is kept with the
names where it was written, so expansion needs no renaming and cannot capture. Every function takes
fuel, so the kernel computes it (`decide +kernel`); a define that uses itself runs out and gives `none`.
Rule data types derive `DecidableEq`. The generator writes `_ruleText` (the rule set verbatim) and
`_ruleRuns` once, `X_parsed` per covered rule in `Agree.lean`, and `X_holds_from_text` /
`X_broken_from_text` in the meaning step, whose statement names only the text, the raw model and
`Rules.lean`. Translation is `proved` only with both `X_agrees` and `X_parsed`. Tests:
`test/common/lean/ParseExamples.lean` (14 examples, among them capture, contextual words, `2.0` as a
whole number, escapes, and rule sets that must not be read), `agree.spec.js` (every covered rule of the
fixtures read from its text; a text changed after the JavaScript parser read it is refused, naming
`X_parsed`; verdicts derived as `X_holds_from_text`).

Still trusted: that `_ruleText` is the stored text, and `Parse.lean` as the reading of the syntax
(small and readable beside the grammar figure).

## Language models

**Now.** Generating the Lean files calls no language model; the plugin calls one only to summarize a
result after the verdict (`summarizeResult`, behind `llmSettings`). Add a test that `buildProgram`
runs with networking stubbed to fail. Rules drafted through `src/common/leanDraft.js` are marked
"drafted, please review" in the run record until a person saves them unchanged or edits them.

## Tests

- Planted generator mistakes, each must give a tool error, never a verdict: swap `==` and `!=`; swap
  `src` and `dst` (targets inside the scope; outside it both fields are empty); `T` for
  `descendants(T)`; drop a `where`; drop a node; change an attribute; redirect a pointer.
  **Now** also: `always` written as `never`; a run start dropped from the reached set.
- Verdicts unchanged on every rule in the tutorial, the statechart example, BlueROV2 (722 elements)
  and the car (9,497).
- Record the added time and memory; the car stays within 2 minutes to check and 5 to prove.
- Every new theorem rests only on `propext`, `Classical.choice` and `Quot.sound`; no `native_decide`.
- `prototype/check.sh` keeps passing until `Rules.lean` replaces it.

**Done when** all tests pass and the run record lists, per rule, whether its translation was proved.

## Order and the paper (abstract Jan 4, paper Jan 11)

| When | Work | What the paper can say |
|---|---|---|
| now | Task 0, timing on the car | the pointer encoding is proved per run |
| by ~Jan 8 | Task 1 wave 1, Task 2 with its exit test on the case studies | per rule, whether its translation was proved |
| done 2026-12-23 | Task 3 on BlueROV2 and the car | verdicts derived from the rule's meaning |
| after | waves 2–3, Task 4, Task 5, LLM test | future work |

The paper claims only what has run on the case studies by the deadline, worded per rule as above.
