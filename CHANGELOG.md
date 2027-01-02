# Changelog

What changed for users of webgme-lean, newest first. How to write entries and choose the version number:
[docs/releasing.md](docs/releasing.md).

## [Unreleased]

## [0.2.0] - 2027-01-01

### Changed

- The tab for writing and checking rules is called *RuleManager*; it was *ConstraintManager*. Its id, `LeanEditor`, is
  the same, so configurations and `validVisualizers` lists need no change. A plain server shows the new name at once. A
  webgme-cli studio copied the name when it imported the tab; to show the new one, remove the tab and import it again:
  `webgme rm viz LeanEditor`, then `webgme import viz LeanEditor webgme-lean --skip-install`. Importing it again without
  removing it first adds a second tab, under another id.

### Added

- A documentation site built from `docs/` (MkDocs, for Read the Docs), with a tutorial: add webgme-lean to a studio
  made with webgme-cli, and check rules over the runs of a mission chart.

## [0.1.0] - 2027-01-01

First release.

### Requirements

- Node 22.12 or later, WebGME 2.50 or later, and Lean 4.37.0 through elan.
- The evidence store's notifications need WebGME 2.53 (webgme-engine 2.35); with older versions it runs without them.

### Added
- The evidence store keeps each proof's run record (the Lean project as it ran, the claims and the recheck script) in
  its own database, next to the proof: GridFS in MongoDB, or in memory. It gives it only to users who may read a
  project with that result. Checks no longer write to WebGME's blob storage unless the server sets `keepRunRecords`,
  which saves the run record, and the error log of a failed check, as artifacts as before. Proofs stored by an
  earlier version keep their link to WebGME's blob storage.
- Limits for a server, in WebGME's configuration under `config.plugin.CheckWithLean`: the memory and threads of each
  Lean command (Lean's `-M` and `-j`; 16 GB and Lean's own choice by default), and how many Lean commands run at a time,
  over all checks and WebGME's worker processes (2 by default). A proof that needs more memory ends without a verdict,
  and what Lean could not decide under a limit is not kept for later checks, so raising the limit is enough.
  See [packaging.md](docs/packaging.md#limits-and-the-sandbox).
- `sandbox: true` runs each Lean command of a check in bubblewrap (Linux): no network, an empty environment, and no
  files but the system's programs, the Lean version, the Lean project (read only) and the check's own folder.
- The package holds only what a WebGME server needs: the plugins, the ConstraintManager, the routers for drafting and
  the evidence store (off until configured), and the Lean library. The StateChart seed and its theory, the examples,
  the documentation and the demo server stay in the repository, and there is no API for Node programs without WebGME
  (`dist/`).
- Rules over the concepts of any WebGME metamodel, checked on a model by Lean. *Holds* and *Broken* are both proved, and a broken
  rule names the elements at fault.
- Rules that travel with libraries ([docs/libraries.md](docs/libraries.md)): CheckWithLean also checks the rule sets kept on
  the roots of the project's libraries, those for the checked model, with the project's concept keys and the library's name
  in front of each rule. A library's theory is installed on the server under `theories/<Library>/`, and before Lean runs
  the plugin checks that every concept the theory names is in the library. Option `libraryRules`, on by default.
- For rules of four common shapes, a proved statement of what the rule means in every model.
- `isSet(x->p)`: the pointer is set, to a target or to null. WebGME tells a null pointer from an unset one; the Lean model now
  records both (`_nullPointers`). `x->p == null` keeps its meaning, "has no target", for both.
- Which runs count is part of a language's runs: `progress` (`"events"`, the default; `"forced"`, a run may stop where no forced
  step leads out; `{"steps": N}`) and `loops` (`"kept"`, the default; `"fair"`; `"dropped"`), with `forced` naming the forced
  steps by an attribute and its value. `lean/WebGMELean/Runs.lean` defines a run once and proves, for every graph of steps, what
  `always` and `eventually` amount to with each setting. With loops dropped and no run that ends, a rule is *Not shown*.
- Functions on text: `csvToStrings(x.a)` gives the names in a comma-separated text, which `all` and `any` range over;
  `isInt(x.a)` and `stringToInt(x.a)` read a whole number written as text. They are written in Lean
  (`lean/WebGMELean/Text.lean`), and the generated Lean calls them.
- A function of a theory may give a list (`"returns": "List String"`, or a list of a concept's elements) for `all` and `any`.
- The translation check and the verdicts from the meaning cover `x.parent` (compared with an element or another parent),
  `all`/`any` over `x.children`, `x.siblings` and `csvToStrings(...)`, `x in y.children`, `x in y.siblings`, `<`, `<=`, `>`
  and `>=` on whole numbers, and the three functions on text. A variable of `Rules.lean` now holds a value: an element or a
  text. The raw model records each node's parent. No rule that was covered changes its meaning.
- The translation check and the verdicts from the meaning cover `always`, `never` and `eventually` over discrete runs, with every
  setting (`Rule.always`, `Rule.eventually` in `WebGMELean.Rules`). For continuous runs, what the theory reads of the model is
  checked against WebGME for each model (`X_reads`, outcome `inputs proved`); the theory's equations stay trusted.
- Lean reads each rule from the text of the rule set (`lean/WebGMELean/Parse.lean`) and proves it is the rule that was checked
  (`X_parsed`); verdicts are stated about the rule as written (`X_holds_from_text`). The JavaScript parser is no longer trusted
  for rules the translation check covers.
- Nodes are known to Lean by their GUID, not their path, so theorems about two versions of a project name the same node by the
  same number. The second reader works out the GUIDs from the export and compares them with WebGME's.
- Project structure, checked in Lean before any rule and for any language: GUIDs are unique, following containers and bases never
  loops, and only the root lacks a container and only the root, the FCO and library roots lack a base
  (`lean/WebGMELean/Structure.lean`). If a claim fails, the nodes are named with proofs and no rule is checked.
- The META check: what the metamodel requires of each element is decided as WebGME's own META check decides it
  (`checkNode`), and proved in Lean, one theorem per element (`lean/WebGMELean/Metamodel.lean`): pointers, sets and
  attributes the concept does not have, targets, members and children of no allowed concept, bounds per target, read-only
  attributes, and attribute values by enum, type, range and regular expression. Broken elements are reported in WebGME's
  words. A pattern with back-references or lookaround leaves that element's META verdict unknown
  ([docs/lean-encoding.md](docs/lean-encoding.md#what-the-meta-rules-mean)).
- Facts about decimal attributes are proved too: `Val.ident` compares `Float`s exactly.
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
- When a `supported` rule is broken, the proof now says that the list of places is complete: every element without support rests on one
  of them.
- A `supported` rule gets a second theorem for every model: which elements lose support when evidence is no longer accepted.
- After each rule, the check asks Lean what the proof rests on. A proof that needs `sorry` or an axiom of its own gets no verdict.
- `never` and `eventually` beside `always`, over the runs that a theory declares for a language. Discrete runs are a start and a
  step concept, with no Lean: `theories/StateChart/StatechartRuns.json` comes with webgme-lean. A language without runs gets *Not
  shown* for such rules.
- The evidence store (`src/routers/evidence`, [docs/evidence-store.md](docs/evidence-store.md)), a router inside the WebGME
  server, checks, on every commit, each element
  that a rule set of the project or of one of its libraries is written for (CheckWithLean's new `listTargets`), and its page
  has one column per source of rules: the project, each library, the metamodel. It tells the editors that have the project
  open when a commit's evidence is ready ("Commit abc1234: evidence is ready", a link to the page), through WebGME's
  `POST .../notification` (webgme-engine 2.35.0, webgme 2.53.0). The page names elements by where they sit in
  the project (`ALC / Assurance / BlueROV AC`), each with a link that opens it in the editor; node paths are not shown.
  It works with login on: a commit is checked with the rights of the user who made it, through a token WebGME makes for
  them, and the page shows a project only to users who may read it. Results go to WebGME's MongoDB server, in a database
  of their own, or to memory.
- Run records can be rechecked without WebGME ([docs/rechecking.md](docs/rechecking.md)): their `recheck/` folder holds
  the Lean project as it ran, the claimed theorems and `recheck.sh`, which rebuilds the project and accepts a claim only
  if Lean knows the theorem and it rests on the standard axioms. The evidence page offers it as *Download for rechecking*.
- Broken-by lists carry each element's GUID and its place by names; plugin messages say "Broken by: Goals / G1" instead of
  giving node paths.

### Changed

- Before Lean runs, the plugin compares the generated rule text and raw model with copies of what it read from the project,
  and gives no verdict if they differ. A change to the generator's input reached every later step alike, so the translation
  check could not see it.

- A theorem counts as accepted only if Lean reported no error ahead of its `#print axioms` answer. Lean adds a theorem whose
  statement it could not read, and then names no axiom; before, the translation check would have counted such a theorem.

- META verdicts come from the META check and no longer from rules generated per concept; the generated Lean has no META
  rules. Attribute values, read-only attributes and the member types of sets are now checked. The bounds on all children
  together, and on all members of a set, are no longer checked, as in WebGME; bounds per target are.
- The ConstraintManager names a broken element by its place in the project (`FM Receiver / Tuner / Input`), as plugin
  messages and the evidence page do, and no longer shows its node path.

- Every check has a folder of its own, `lean/Generated/runs/run-<random>`, removed when the check ends. Checks no longer
  wait for each other; only building the library is done by one at a time. See
  [incremental-checking.md](docs/incremental-checking.md#the-folder-of-a-run).
- When Lean fails (time limit, crash, Lean not found, or an error of the plugin), the generated files and the log of each
  command are saved as a second artifact of the run, `lean-error-log.zip`, and the result has a warning. The run record
  stays the first artifact.
- Compiled types and rules are kept by the hash of what they were made from (`lean/Generated/cache/`), so projects keep
  theirs side by side: going from one project to another and back no longer compiles the types again.
- The environment variables `WEBGME_LEAN_THEORIES` and `WEBGME_LEAN_DIR` are gone. Theories are in the app's `theories`
  folder; the Lean project is the app's `lean` folder, or `node_modules/webgme-lean/lean`. A webgme-cli studio reads every
  variable that starts with `WEBGME_` as a setting, and did not start when one of the two was set.
- A rule with `always` in a set without a theory is *Not shown*, no longer refused.
- Rules about discrete runs are generated as `Runs.Always` and `Runs.Eventually`, no longer as `reachableStd` and `supported`.
  With the default settings they mean the same, and give the same verdicts and named places. The runs JSON now says `progress`
  as a setting; the old free text is refused with the accepted values.
- `reachableVia` and `connected` are replaced by `reachableStd` and `connectedStd`. The check says so when it meets them.
