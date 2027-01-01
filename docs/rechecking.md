# Rechecking a result without WebGME

Every check leaves a run record: a zip of what was given to Lean and what came back. Since this version the record has
a folder `recheck/`. It holds the Lean project exactly as it ran, the theorems the result claims, and a script. With
Lean installed, anyone can recheck the claims on their own machine. No WebGME, no database, no network beyond elan's
first download of Lean. You trust only Lean.

## Getting a record

- **Evidence page:** open a result, open an element, and use *Download for rechecking* under its rules.
- **REST:** `GET <evidence store>/api/proofs/<input hash>/record`, as a user who may read the project. The input hash
  is in the evidence store's records of each checked element (`inputHash`).
- **Plugin run:** only when the server sets `keepRunRecords` ([packaging.md](packaging.md#limits-and-the-sandbox)):
  CheckWithLean then adds the record to its result as an artifact (`lean-check`), downloadable from the plugin's
  results dialog. It is always the first artifact. A second one, `lean-error-log`, is there only when Lean failed; it
  is for finding out why, not for rechecking ([what it holds](incremental-checking.md#the-folder-of-a-run)).

## Rechecking it

```bash
unzip lean-check-*.zip -d record
cd record/recheck
bash recheck.sh
```

It needs `lake`, which comes with Lean through [elan](https://lean-lang.org/install). The version is the one in
`lean-toolchain` (4.37.0), and elan fetches it the first time. Nothing else is installed.

The script:
1. builds the library and the generated modules with `lake build`;
2. checks each module that holds claims (`modules.txt`) again with `lake env lean`, with a `#print axioms` for every
   claimed theorem added at the end;
3. accepts a claim when Lean knows the theorem and it rests on `propext`, `Classical.choice` and `Quot.sound` at
   most. That is the same test the plugin applies before it reports a proof.

It prints one line per claim, `ok`, `NOT ACCEPTED` (with the axiom, `sorryAx` for a proof that failed) or
`NOT FOUND`, and ends with `N of M claims rechecked`. Exit code 0 means every claim was accepted, 1 means some were
not, 2 means Lean is missing. Logs are in `out/`.

How long it takes, on an AMD Ryzen 7 9800X3D:

| Record | Claims | Fresh folder | With `.lake` built |
| --- | --- | --- | --- |
| SignalFlow, the tutorial's rules | 278 | not timed alone | 31 s |
| BlueROV2, the whole safety argument (Assurance, rules from its libraries) | 1,526 | 69 s, 1.5 GB | 48 s |

## What the folder holds

| File | What it is |
| --- | --- |
| `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | The Lean project, as in webgme-lean's `lean/` |
| `WebGMELean.lean`, `WebGMELean/` | The library of general theorems, as installed on the server |
| `Generated/` | The modules the check wrote: `Domain`, `Constraints`, `Structure`, `Check`, `Verdict`, `General`, `Agree`, `Meaning`, whichever this run had |
| `claims.tsv` | Each claimed theorem and what it stands for |
| `modules.txt`, `namespaces.txt` | Which modules to check, and the namespaces their theorems are in |
| `recheck.sh` | The script |
| `README.md` | These steps, for the one record |

Next to the folder, the record keeps the rule text (`constraints.txt`), the model as WebGME gave it (`model.json`),
the result (`evidence.json`, `results.json`) and Lean's output from the run.

## What the claims are

They come from `evidence.json`:

| Claim | Theorem |
| --- | --- |
| The project is in shape (GUIDs, containers, bases) | `Structure_GuidsUnique` and the others |
| The generated Lean holds the model as read | `_kids_faithful_N`, `_ptr_faithful_N` and the other self-checks |
| A rule holds / is broken | `X_holds` / `X_broken`; for a broken one also `X_broken_at`, the exact elements |
| An element meets the META, or breaks it exactly so | `_meta_<element>` (`Generated/Meta.lean`) |
| The Lean says what the rule says | `X_agrees`, and `X_parsed` for the rule read from its text |
| What the rule means, for every model | `X_means`, `X_withdrawn` |
| The verdict, again, from the rule text and its meaning | `X_holds_from_text` / `X_broken_from_text` |

A rule that Check.lean could not prove holds is claimed through Verdict.lean, which proves it broken. So a run with
broken rules shows errors in `out/Check.log`. They are expected: they are how Lean says a rule is false, and they
are not claims.

To read what a theorem states: `grep -n "theorem <name>" Generated/*.lean`.

## What a recheck does not cover

- **The path from WebGME to the Lean files.** That `Generated/Domain.lean` is the model WebGME stored rests on the
  export and the generator. The self-checks and the agreement theorems narrow this for the forms they cover
  ([lean-encoding.md](lean-encoding.md)). To recheck that part too, compare `model.json` with the project, or run
  CheckWithLean again on the same commit: the same input gives the same Lean files (the evidence store keys proofs by
  their hash).
- **That the record is the one the server made.** Nothing is signed. A record proves what its own files say, which is
  all a recheck needs, but it does not prove which commit it came from.
- **Lean itself.** As with any Lean proof, the kernel is trusted.

Records made before this version have no `recheck/` folder. The page then shows *Lean files* instead.
