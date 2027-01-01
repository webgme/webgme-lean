# Following renames in the metamodel (spike, Dec 29, 2026)

**Question.** When a language evolves and a concept, attribute, pointer or set is renamed, can the rules follow, so
users do not rewrite them, with a proof that they still mean the same?

**What WebGME does.** The meta editor can carry a rename through the project (`webgme-engine`
`src/common/core/users/metarename.js`): an attribute, pointer or set is renamed on every node that has it, in every
concept of the same inheritance line; the commit says `rename concept [old->new] of [path]`. A concept is renamed by its
`name`; it keeps its path and GUID, and models refer to it by those. A concept from a library cannot be renamed.

**The theorem** (`lean/WebGMELean/Rename.lean`, on the standard axioms). A `Renaming` gives new names for concepts,
attributes, pointers and sets; `Renaming.rule` renames a rule. If the new model and metamodel are the old ones with
names renamed and nothing else changed (`Renamed`), then

    Holds M' m' d env (ρ.rule r) ↔ Holds M m d env r

for every rule of the language (quantifiers, `unique`, `supported`, texts, `always`/`eventually`). Conditions: no two
concepts get the same name (`c_inj`); the empty name stays empty; `src` and `dst` keep their names, because `supported`
and runs read the standard connection pointers by name. Attribute, pointer and set names need no condition at this level.
Text in quotes in a rule is data and is not renamed.

**Tried** on two StateChart mission charts (the StateChartMissions exemplar of
[webgme-lean-scriptorium](https://github.com/webgme/webgme-lean-scriptorium)), with three rule mistakes planted first:
`State` → `Mode`, `InitState` → `StartMode` (concepts), `event` → `trigger` (attribute), `dst` → `target` (pointer),
renamed with WebGME's own `metaConceptRename`. Concepts kept their GUIDs; each model's data equals the old data renamed;
10 rules rewritten by the same map give the same verdicts and the same broken elements on both models, all proved, all
translation-checked and proved from the meaning.
The spike also renamed `dst`, which the theorem's conditions leave out: its rules use neither `supported` nor runs, so it
makes no difference there, but the theorem as stated does not cover that rename. Weakening the condition to rules
without `supported` and runs is possible.

**Not done yet.**
- Per model: rename the raw table (`RawNode`) and have the kernel check that the new table is the old one renamed, so the
  old verdicts carry over without a new check (needs lookups under injective attribute, pointer and set renames).
- Finding renames: from two versions of the metamodel (a concept: same GUID, new name; an attribute, pointer or set: the
  old name gone, a new one of the same kind, the values moved) and the commit message.
- Rewriting rule files through the parser rather than by tokens: names that appear in quotes as names
  (`pointingTo(s, T, "dst")`), and variables named like a concept.
- Theories: run declarations (JSON) can be renamed the same way; hand-written theory Lean cannot.
