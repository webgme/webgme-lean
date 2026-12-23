# Changelog

What changed for users of webgme-lean, newest first. How to write entries and choose the version number:
[docs/releasing.md](docs/releasing.md).

## [Unreleased]

First release, to become 0.1.0.

### Requirements

- Node 22.12 or later, WebGME 2.50 or later, and Lean 4.37.0 through elan.

### Added

- Rules over the concepts of any WebGME metamodel, checked on a model by Lean. *Holds* and *Broken* are both proved, and a broken
  rule names the elements at fault.
- For rules of four common shapes, a proved statement of what the rule means in every model.
- `isSet(x->p)`: the pointer is set, to a target or to null. WebGME tells a null pointer from an unset one; the Lean model now
  records both (`_nullPointers`). `x->p == null` keeps its meaning, "has no target", for both.
- Option "Read the model twice" (`compareReading`): the model is also read from WebGME's export by a second reader that
  does not use WebGME's core (`src/common/rawProject.js`); no verdict if the readings differ. `evidence.json` records
  `reading`.
- The translation check and the verdicts from the meaning now also cover `one`, `x in y[Set]` and pointers to several
  concepts. `WebGMELean.Rules` has `Rule.one` and `Rule.inSet`, and its raw model answers `Query.set` (the members of a
  set).
- `WebGMELean.Rules`: the rule language as data and what a rule means (`Holds`) over a raw model in WebGME's terms, the
  reference that generated rules are to be proved against (research/translation-check/plan.md).
- The translation check: for each rule, `X_rule` (the rule as data), `X_faithful` and `X_agrees`, which proves that the
  generated proposition holds exactly when the rule does, for every model with those facts. `evidence.json` reports it per
  rule under `translation`. `Rules.lean` now reads a link of `supported(...)` that leads nowhere as the generator does: it
  supports nothing. `unique` is in the rule language as data.
- Verdicts derived from what the rule means (translation check, Task 3): after the check, `Meaning.lean` proves each covered
  rule's facts about the model as WebGME reports it (`_raw`, a plain table from `model.json`) and from them
  `X_holds_by_meaning` or `X_broken_by_meaning`. `evidence.json` reports it per rule under `meaning`; the option `byMeaning`
  turns it off. `Rules.below` lists nodes parent first, as the generated model does (same nodes, so no rule changes meaning).
- `_ptr_faithful_N`: on every run, Lean proves that each typed pointer field agrees with the pointer recorded in `_pointers`. A
  failed self-check of the generator is now a tool error with no verdict.
- The *ConstraintManager* tab for writing and checking rules, and the CheckWithLean plugin for scripts.
- `always` rules about behavior over time, for languages with a theory. The equations of a theory are written by hand and trusted.
- Optional: drafting rules from plain English with a language model, and checking every commit.
- In the Lean check: `define`, `all(x in C, ...)` and `any(x in C, ...)` over any collection, `pointingTo(x, T, "p")`, `x.siblings`,
  and `x in y.children`.
- `connectedStd` and `reachableStd`, which read the `src` and `dst` of a connection, directed or undirected as the rule says, and
  `reachableBy` for chains of a pointer. Reaching is proved once for every model (`WebGMELean.Reach`).
- Functions written in Lean, given to rules by a theory on the server. Theories can be kept in one folder per project kind.
- After each rule, the check asks Lean what the proof rests on. A proof that needs `sorry` or an axiom of its own gets no verdict.
- `never` and `eventually` beside `always`, over the runs that a theory declares for a language. Discrete runs are a start and a
  step concept, with no Lean: `theories/StateChart/StatechartRuns.json` comes with webgme-lean. A language without runs gets *Not
  shown* for such rules.

### Changed

- A rule with `always` in a set without a theory is *Not shown*, no longer refused.
- `reachableVia` and `connected` are replaced by `reachableStd` and `connectedStd`. The check says so when it meets them.
