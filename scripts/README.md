# Pure Lean 4 Build, Replay, and Audit Helpers

All repository verification helpers are implemented in pure Lean 4 (`ArtinTools/`, `audit_lean_sources.lean`, `build_proofs.lean`, `replay_local.lean`, and `statement_audit.lean`) and registered as targets in [`formalization/lakefile.lean`](../formalization/lakefile.lean).

## Expected environment

- Lean 4.34.1 (`leanprover/lean4:v4.34.1`).
- Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The OAI modules listed in `formalization/erh-deps.json`, plus the local Artin modules.

## Standard Lake clean-checkout reproduction

From a fresh clone (using the Lean `v4.34.1` toolchain with full static libraries):

```sh
cd formalization
lake exe cache get
lake build
```

`formalization/lakefile.lean` and `formalization/lake-manifest.json` pin `mathlib4` at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` and mark `ArtinFormalVerification`, `ArtinTwo`, and `ArtinAllBases` as `@[default_target]`. To run the standalone statement/axiom check and Git-blob source audit in pure Lean:

```sh
cd formalization
lake env lean ../scripts/statement_audit.lean
lake exe audit_lean_sources --root .
```

`audit_lean_sources` also accepts `--root /path/to/staged-mathlib` for non-standard layouts.

## Staged Linux/WSL checkpoint and replay helpers

For a staged workspace layout (`src/`, `build/`, `logs/`, `libs.txt`, `lean/bin/`), set `ARTIN_BUILD_ROOT` (defaults to `/root/artin-4341`):

```sh
cd formalization
ARTIN_BUILD_ROOT=/path/to/staged-workspace lake exe replay_local -- --check-only
```

- `--check-only` verifies the five default roots, 1,102 source and SHA-256 dependency stamps, `.olean` presence, saved axiom logs (`ArtinFormalVerification`, `ArtinTwo.FromERH`, `ArtinTwo`, `ArtinAllBases`, `ArtinAllBases.Examples`), and `logs/kernel-replay-passed.tsv` without running `lean` or `leanchecker`.
- `ARTIN_BUILD_ROOT=/path/to/staged-workspace lake exe build_proofs ArtinTwo --threads 3` compiles a dependency closure topologically with SHA-256 `.ok` stamp caching.
- `ARTIN_BUILD_ROOT=/path/to/staged-workspace ARTIN_REPLAY_JOBS=2 lake exe replay_local ArtinTwo` replays modules with `leanchecker -v`.

`ArtinTools/Hash.lean`, `ArtinTools/Graph.lean`, `build_proofs.lean`, and `replay_local.lean` import only Lean core (`Init` + `Lean.Data.Json`), so on a Lake-free staged workspace they can also be compiled directly with `lean -c` and linked with `leanc` (or `libleanshared.so`). Do not treat a successful partial run as completion: record the full module count, the final theorem's axiom output, and the replay completion line.
