**Title: Let Lean check the WebGME-to-Lean translation**

**Goal.** Today the generated Lean is tested, not proved. After this work, every run contains Lean theorems that the generated rules mean what WGL says, and that the generated model matches the data read from WebGME. If such a theorem fails, the run reports a tool error and gives no verdict.

**Worked example.** `~/.buzz/RESEARCH/WGL_AGREEMENT/`, run with `./check.sh <path to lean 4.37.0>`. `WGL.lean` defines a core of WGL, `Agree.lean` proves one rule, and four `Bad*.lean` files must be refused. A wrong rule fails in `X_agrees`; a wrong attribute, a missing node or a search depth that is too small fails in `Faithful`.

**Task 0. Check pointers inside the generated model (do this first)**
- Each pointer is written twice: as a typed field and as an id in `_pointers`. Generate `_ptr_faithful_*` theorems that the two agree for every node, in blocks like `_kids_faithful_*`. A typed field is empty when its target is outside the scope; the theorem must allow exactly that.
- Sets and attributes are written only once today, so there is nothing to compare them with until Task 3 adds the raw table.
- This needs nothing from the other tasks.

**Task 1. Define WGL in Lean**
- Add `lean/WebGMELean/Wgl.lean` with the syntax (`Rule`, `Term`, `Coll`), a raw model (`Query → Val`) and the meaning (`Holds`). Start from `WGL.lean` in the worked example.
- First version: `forall`, `exists`, `where`, `and`, `or`, `not`, `implies`, `==`, `!=`, attributes, pointers, `null`, `T`, `descendants(T)`, `supported`. Then `unique`, `one`, `count`, `<`, `<=`, sets.
- Define `supported` with the existing `Argument.Supported`. The prototype's own version is too slow.
- `Holds` must follow the documented rules for unset pointers and for targets outside the scope.

**Task 2. Prove each generated rule**
- In `buildProgram` (`src/common/leanCheck.js`), also write each rule as data, `X_rule : Rule`. Produce it from the parsed rule in a separate function that does not call `translateProp`.
- Generate `Faithful raw d checked`: the typed model and the raw model have the same elements, attributes, pointers and containment, for everything the rules read.
- Generate and prove, for every model:

```lean
theorem X_agrees (f : Faithful raw d checked) :
    X checked ↔ Wgl.Holds d raw [checked._id] X_rule
```

- Put it in `General.lean`: it changes only with the rules or the metamodel. `Agree.lean` has a worked example.
- For a form not covered yet, report "translation not checked" for that rule. Never skip it silently.
- `d` is how many levels `descendants` goes down. Use the generator's own `_depth`, which `_descendants_complete` already proves is enough.
- **Exit test before Task 3:** the generated proof must succeed for every covered rule in `docs/constraint-tutorial.md` and in both case studies. The example's proof handles only one simple rule; nested quantifiers, `where`, pointer chains and `supported` still have to be shown to work. If many rules fail, change the design instead of adding special cases.

**Task 3. Prove each generated model (together with Task 4)**
- Write the described nodes (`model.json`) to Lean as a plain table, `raw`, in search trees like the existing `_Tree`. Its keys must be WebGME's own names for concepts, attributes and pointers, never names derived from the generated Lean. Otherwise one naming bug could affect both sides and go unnoticed.
- Prove `Faithful raw _depth checkedModel` with `decide +kernel`, in blocks of 64 nodes like `_kids_faithful`.
- From `X_agrees` and this, derive `X_holds_in_WGL` or `X_broken_in_WGL`. Report these as the verdict.

**Task 4. Check the reading of WebGME**
- Task 3 depends on this: without an independent reader, a mistake in `model.json` would reach both sides of the comparison.
- Write a second, small reader that takes nodes straight from the exported project JSON, without the code that builds `model.json`.
- Compare both tables on every run and stop with a tool error if they differ. This is a test, not a proof.

- Also cover "Constraints only", where the generator chooses which nodes Lean sees and Lean does not check that choice. Run a set of rules and models with and without it, and require the same verdicts for the rules. This too is a test, not a proof.

**Task 5. Parse the rule text in Lean (later)**
- Write a WGL parser in Lean and prove `parse "<rule text>" = some X_rule` for each rule. The JavaScript parser is then no longer trusted.

**Tests**
- Plant generator mistakes: swap `==` and `!=`, swap `src` and `dst`, use `T` for `descendants(T)`, drop a `where`, drop a node, change an attribute, redirect a pointer. For the `src` and `dst` swap, use targets inside the scope; outside it both fields are empty and the swap would not show. Each must give a tool error, never a verdict.
- Run all rules in `docs/constraint-tutorial.md`, plus BlueROV2 (722 elements) and the car (9,497). Verdicts must not change.
- Record the added time and memory. The car must stay inside the existing limits: 2 minutes for the check and 5 for the proof.
- Every new theorem may rest only on `propext`, `Classical.choice` and `Quot.sound`. No `native_decide`.

**What stays trusted.** Reading the project from WebGME, the choice of nodes in "Constraints only", the rule parser (until Task 5), our definition of WGL's meaning, and theory files named with `uses`. `X_agrees` holds for every model, but only for that one rule. It does not prove the generator correct for all rules, so do not describe it that way.

**Language model.** Add a test that no language model is called while the Lean files are generated. Mark rules drafted by a language model as "drafted, please review" in the run record.

**Done when** all tests pass and the run record lists, per rule, whether its translation was proved.
