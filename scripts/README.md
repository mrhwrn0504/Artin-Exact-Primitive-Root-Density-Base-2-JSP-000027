# Build and replay helpers

These scripts are the memory-bounded runner used for this project snapshot. They invoke stock Lean and verify source/dependency digests against the pinned ERH manifest.

## Expected environment

- Lean 4.34.1.
- Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- The OAI modules listed in `erh-deps.json`, plus the local Artin modules.
- A Linux/WSL workspace where the source tree, `build/`, `logs/`, and dependency search path are staged.

The original runner used `/root/artin-4341` as its Linux workspace. Set `ARTIN_BUILD_ROOT` to another root for `build_proofs.py`. The staging/setup scripts used to create that original machine environment are not included here, so this is a runner snapshot rather than a one-command clean bootstrap.

## Commands

From the staged source directory:

```sh
python3 scripts/build_proofs.py ArtinTwo --threads 3
ARTIN_REPLAY_JOBS=2 python3 scripts/replay_local.py ArtinTwo
```

The first command compiles the selected dependency closure in dependency order. The second checks source stamps, scans recorded reports for `sorry` and unexpected axioms, then replays each module with `leanchecker`. To audit that the staged Mathlib and Lake package Lean sources match their pinned Git commits, run `python3 scripts/audit_lean_sources.py --root /path/to/mathlib`; this check uses GitHub's recursive tree API.

`ARTIN_REPLAY_JOBS` controls the number of independent `leanchecker` processes. The replay script first validates the full dependency closure and its exact source stamps, then records each pass in `logs/kernel-replay-passed.tsv` with its dependency digest. A rerun skips only source-matched passes. Failures are recorded in `logs/kernel-replay-failures.log`. Use a modest worker count appropriate for available memory.

Do not treat a successful partial run as completion. Record the full module count, final theorem's axiom output, and the replay completion line.
