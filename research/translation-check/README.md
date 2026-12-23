# Translation check: letting Lean check the WebGME-to-Lean translation

Today the Lean files a run generates are tested, not proved. This folder holds the work toward
proving, on every run, that each generated rule means what the rule text says and that the generated
model matches the data read from WebGME.

| File | What it is |
|---|---|
| [plan.md](plan.md) | The current plan, adjusted to the code as of 2026-12-22. **Start here.** |
| [spec-original.md](spec-original.md) | The first spec, kept as written. It calls the rule language "WGL". |
| [prototype/](prototype/) | A feasibility prototype in core Lean: the rule language as data, one rule proved to agree, and four planted mistakes that must be refused. |

Run the prototype with Lean 4.37.0:

```sh
research/translation-check/prototype/check.sh ~/.elan/toolchains/leanprover--lean4---v4.37.0/bin/lean
```

It ends with "All as expected." Every theorem rests only on `propext`, `Classical.choice` and
`Quot.sound`.

This folder is not part of the npm package. The prototype keeps its original name, `WGL`; the code we
build from it will not (see "Name" in the plan).
