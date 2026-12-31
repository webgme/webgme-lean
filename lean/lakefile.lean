import Lake
open Lake DSL

package «webgme-lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib WebGMELean where
  globs := #[.submodules `WebGMELean]

/-- The modules that CheckWithLean generates: `Domain` (types), `Constraints` (constraint defs,
imports Domain), `Check` (the model, imports Constraints) and more. CheckWithLean does not build
them with Lake: every check compiles them in a folder of its own (`Generated/runs/`, see
docs/incremental-checking.md). The library is here for the recheck folder of a run record, which
has a copy of this file and builds them with Lake. -/
lean_lib Generated where
  globs := #[.submodules `Generated]
