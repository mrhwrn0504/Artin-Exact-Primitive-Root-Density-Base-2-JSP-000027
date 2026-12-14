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
python3 scripts/replay_local.py ArtinTwo
```

The first command compiles the selected dependency closure in dependency order. The second checks source stamps, scans recorded reports for `sorry` and unexpected axioms, then replays each module with `leanchecker`.

Do not treat a successful partial run as completion. Record the full module count, final theorem's axiom output, and the replay completion line.
