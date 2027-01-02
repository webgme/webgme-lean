# Incremental model checking

There are two different incrementality problems:

1. **Domain compilation** (this page): reuse Lean `.olean` files for the parts that
   did not change, the META while constraints are edited and both while the instance changes.
2. **Model deltas** — the instance changes by a few nodes; do not re-evaluate every
   constraint from scratch. That needs a general incremental engine (Differential
   Datalog), not Lean elaborator tricks or per-pattern JS caches. See
   [datalog-incrementality.md](https://github.com/webgme/webgme-lean/blob/main/docs/datalog-incrementality.md).

## Domain compilation reuse

Elaborating the domain types is the expensive part of a check on a large META: on
ALC's BlueROV (497 concepts) it takes about 35 of the 40 seconds. The META changes
rarely, the constraints change while they are written, and the model changes all the
time. The generated Lean program is split along those lines so that only the part that
changed is compiled again.

## What is reused

`leanCheck.buildProgram` returns the check as three modules, plus a single-file form:

| Field | File | Contents | Imports | Changes when |
| --- | --- | --- | --- | --- |
| `domainModule` | `Generated/Domain.lean` | The types of the META's concepts | | The META changes |
| `constraintsModule` | `Generated/Constraints.lean` | Constraint propositions and their `Decidable` instances | `Generated.Domain` | The constraint text changes |
| `modelModule` | `Generated/Check.lean` | Node values, `resolve`, `_Contained`, `theorem … := by decide` (constraints) | `Generated.Constraints` | Every run |
| `source` | `model.lean` in the run record | All of the above in one file | | Any of them changes |

Every check has a folder of its own, [see below](#the-folder-of-a-run). `CheckWithLean` writes the three files there.
The compiled `Domain` and `Constraints` are kept in `lean/Generated/cache/`, each under the hash of what it was made
from: the text of the module and of what it imports, the library, and the version of Lean. A check takes them from
there, and compiles one only when no check before it had the same. Then it runs Lean on `Generated/Check.lean`, and
if a rule is broken, on `Generated/Verdict.lean` ([why](lean-encoding.md#the-proof-of-a-broken-rule)). The run's
`lean.log` says what was reused.

Three answers that do not depend on the model are kept the same way, as JSON: the project structure check, the
theorems for every model, and the translation check. The cache keeps the types of the 12 languages used last, the rules of 24 rule sets, and 200 answers of each kind; the types
of a language with 500 concepts take 47 MB.

Measured on BlueROV (`/2/k/h/D`, 30 requirements, one constraint):

| What changed | What is compiled | Time |
| --- | --- | --- |
| META (or first run) | Domain, Constraints, Check | about 40 s |
| Constraint text | Constraints, Check | about 6 s |
| Model only | Check | about 6–7 s (12 s for `/2/k/h`, the parent with all requirement models) |

The remaining seconds are Lean loading the compiled modules and elaborating the instance.

Projects keep their compiled modules side by side: checking project A, then B, then A compiles A's types once.

## What still scales with model size

Caching the domain does **not** remove the cost of:

1. Elaborating tens of thousands of node `def`s in `Check.lean`
2. Deciding each constraint theorem (`by decide`) over that instance, and one META theorem per node (`Generated/Meta.lean`)

Those steps grow with the instance. Domain reuse mainly helps when the META/constraint surface is large relative to a single edit, or when you re-check many models against one domain.

## Practical expectations

- Small models (examples, hundreds of nodes): domain reuse is a modest win; total time is dominated by Lean startup and instance elaboration.
- Large models (tens of thousands of objects): instance elaboration and `decide` dominate on the Lean path. For edit-time incrementality on large instances, use the Datalog architecture in [datalog-incrementality.md](https://github.com/webgme/webgme-lean/blob/main/docs/datalog-incrementality.md); keep Lean for audits and certificates.
- Unchanged model, META and constraints: the plugin still rechecks `Check.lean`.

## The folder of a run

The Lean project is the folder `lean` of the app, or `node_modules/webgme-lean/lean` when the app has none. A check
works in a folder of its own inside it, with a random name:

```text
lean/Generated/
  cache/                      compiled modules and answers, by hash; shared by all checks
  runs/run-Xk3f9a/            one check
    Generated/Domain.lean ... what the check wrote for Lean
    build/Generated/*.olean   the modules compiled or taken from the cache
    logs/01-Domain.log ...    each command, how it ended, and what it printed
```

Lean is started in that folder with `LEAN_PATH` set to `build`, then the library (`lean/.lake/build/lib/lean`). The
modules are named `Generated.Domain` and so on in every run, and messages name files as `Generated/Check.lean`.

When the check ends the folder is removed, unless Lean failed: then it stays on the server for a day, with the
generated files and the logs, and the result has a warning that names it. Lean failed when a command ended without an
answer: it ran into its time limit, crashed, or Lean was not found. A broken rule or a rule that Lean rejects is an
answer, not a failure. The plugin stopping with an error counts too. When the server sets `keepRunRecords`, the folder
is saved instead as a second artifact of the plugin run, `lean-error-log.zip` (with `error.txt` if the plugin stopped
with an error), and then removed; if the artifact cannot be saved, the folder stays for a day as well.

## Several users

Checks run at the same time: each has its own folder, and two that compile the same module write the same result to
the cache. Only building the library (`lake build WebGMELean...`) is done by one check at a time (`withLock` in
`src/common/leanRun.js`); after the first build it takes a moment. How many plugins run at once is WebGME's setting,
`server.maxWorkers` (10 unless changed). Lean uses a few hundred MB for a small model and several GB for a large
one, so a server with little memory needs a smaller number.

## Manual check

A run record (the zip from the evidence store) has the three modules. In an empty folder with `Domain.lean`,
`Constraints.lean` and `Check.lean` under `Generated/`, and with `lean/lean-toolchain` copied next to it:

```sh
mkdir -p build/Generated
export LEAN_PATH=build:/path/to/lean/.lake/build/lib/lean
lean -o build/Generated/Domain.olean Generated/Domain.lean
lean -o build/Generated/Constraints.olean Generated/Constraints.lean
lean Generated/Check.lean
```

The [recheck folder](rechecking.md) of a run record does the same with Lake, and checks every claim.

See also [checking-examples.md](./checking-examples.md) for the self-contained example files, which do not use this split.
