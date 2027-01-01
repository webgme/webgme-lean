# Spike: Lean reads WebGME's export (Dec 30, 2026)

Question: can Lean decode a `.webgmex` export (`project.json`) and the kernel prove it equals the generated `_rawTree`?

- `emitObjects.js` transcribes `project.json` into a Lean JSON value (the trusted step, syntax only). `Decoder.lean`
  ports `src/common/rawProject.js` (relid children, `atr` with bases, `ovr` relations, sets, GUIDs computed in Lean).
  `getRaw.js`, `assemble.sh` build `gen/Check_*.lean`; `runlean.sh` runs Lean under a 12 GB cap (always use it).
- A StateChart project with two mission charts (36 objects, 12 nodes): `agrees decoded _rawTree = true` proved by `decide +kernel`, ~0.9 s
  kernel, standard axioms only; three tampered tables refused.
- A BIP project (917 objects, 155 nodes): decoding right (`#eval`), but the kernel proof did not finish in 900 s.
- The kernel works on strings character by character (~0.1 ms, 40–70 KB per character, even for equality), and the
  decoder recomputes chains per node. Parsing the JSON text in Lean: not feasible (`Lean.Json` is `partial`; ~50 KB of
  memory per byte; 3.6 MB would need ~180 GB; an unguarded probe once took the machine down).
- Level 2 (WebGME's SHA-1 keys over canonical JSON): character-level too; out of scope for now.

Recommendation: not into the pipeline as is. A redesign (hashes as hex numerals, interned strings, JS-supplied node
rows checked locally in Lean) could reach seconds; estimate 3–5 days plus a soundness lemma (Bool check to `table`
equality) and float handling. Test interned strings + numeral hashes on the BIP project first (half a day).

Missing in the spike: disambiguated concept keys, floats (never equal, as `Val.ident`), kid order, the soundness lemma.
