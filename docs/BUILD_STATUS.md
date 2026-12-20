# Build and verification status

Latest observed checkpoint: 2026-12-15 Asia/Shanghai.

## Local run

- Lean: 4.34.1.
- Mathlib revision: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Dependency graph for the selected final target: 1,093 modules, comprising 1,081 OAI modules and 12 local modules.
- Successful source-stamped compiler outputs: 1,093 / 1,093; build exit code 0.
- A fresh byte comparison found all 17 local Lean files other than the experimental `ArtinTwo/GeneralBase.lean` identical to their staged replay copies. `GeneralBase.lean` is outside the compiled dependency closure.
- The final `ArtinTwo.artin_two_explicit` statement compiled. The target's axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appeared.
- The combined base-2 and all-base dependency-closure replay passed 1,102 / 1,102 source-matched modules with no failure log. The runner printed `Replay complete 1102 modules`.
- The all-base candidate has been copied into `formalization/ArtinAllBases.lean` and `formalization/ArtinAllBases/`; all eight local Lean source files are byte-identical to the separately compiled and replayed candidate. The integrated main build compiled all 1,098 modules in its dependency graph: 1,090 matching outputs were reused, all 8 newly integrated modules compiled successfully, and there were 0 failures. The main target's axiom report lists only `[propext, Classical.choice, Quot.sound]`; the Examples root reports the same three axioms. An integrated source scan found no `sorry`, `admit`, or declared `axiom`.
- A separate GitHub-tree audit compared the staged Mathlib snapshot at `d13f23b723b8a846827a245b89c10fc7d3f11612` with all 9,112 Lean files in that pinned tree; every Git blob matched. It also matched all 679 Lean files across the eight Lake dependencies to their manifest-pinned commits after normalizing CRLF line endings. Only the generated, unimported `CacheNames.lean` helper was an extra Mathlib-side Lean file. See `scripts/audit_lean_sources.lean` and `docs/PROVENANCE.md`.
- A cached-only final replay rechecked all 1,102 source and dependency stamps, found 1,102 matching prior passes, and reported 0 modules remaining. The base-2 target and integrated all-base target each list only `propext`, `Classical.choice`, and `Quot.sound`.

The compiler count refers to cached outputs matching the recorded source/dependency digest. The replay count refers to source-matched checkpoint passes. Neither is a proof-completion percentage.

## Audit results

1. **Build — PASS for both the base-2 target and integrated all-base target.** The original 1,093-module target closure compiled; the combined all-base build graph had 1,098 modules and exited 0 with 8 newly built modules and no failures.
2. **Kernel replay — PASS.** The combined dependency closure contains 1,102 modules. All 1,102 passed `leanchecker`, the runner printed its completion line, and the cached-only final rerun found no pending modules or failures.
3. **Axiom audit — PASS after replay.** `ArtinTwo.artin_two_explicit`, `ArtinAllBases.artin_all_valid_bases`, its explicit count form, and the checked example targets list only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` appears in the saved target reports.
4. **Statement audit — PASS.** `ArtinTwo.artin_two_explicit` counts primes \(p\le x\) with `orderOf (2 : ZMod p) = p - 1` and has the stated Euler product times \(\int_2^x dt/\log t\). The standalone `scripts/statement_audit.lean` check exited `0` (`AUDIT EXIT: 0`), verifying `set_option pp.all true` signatures, pure-Mathlib `IsPrimitiveRoot` bridges (`artin_infinite_of_valid` and `artin_infinite_iff`), and `[propext, Classical.choice, Quot.sound]` across all 16 audited `#print axioms` targets.
5. **Upstream provenance — PASS for the pinned inputs.** A fresh byte-level Git-blob comparison found all 1,081 OAI modules in `erh-deps.json` match their pinned blobs at OpenAI/math commit `0a7d702ba75db81ba09de7600adeefcd637588c1`; replay preflight also validated source/dependency stamps at the recorded Lean and Mathlib revisions. `FromERH.lean` specializes the pinned theorem `OAI.NumberTheory.ERH.extended_riemann_hypothesis` to each Kummer splitting field; that theorem's formal statement quantifies over every analytic continuation agreeing with the Dedekind zeta series for `Re(s)>1`, and asserts the critical-strip zero condition. The independently published MIT and Waterloo reports record successful independent checks of the upstream ERH formal development. This verifies the imported formal dependency and its stated target, not by itself the local Artin assembly or the paper's human mathematical exposition.
6. **JSP-000027 scope — Lean replay PASS; standard Lake bootstrap configured and spot-checked.** The official problem asks for every admissible base. `ArtinAllBases.artin_all_valid_bases`, `artin_all_integers`, and `artin_infinite_iff` state that scope and passed the combined 1,102-module kernel replay with only the three standard Lean axioms (`scripts/replay_local.lean --check-only`). `formalization/lakefile.lean` and `formalization/lake-manifest.json` now pin `mathlib4` via Git at `d13f23b723b8a846827a245b89c10fc7d3f11612` with `ArtinFormalVerification`, `ArtinTwo`, and `ArtinAllBases` as `@[default_target]`, plus pure-Lean tooling executables `audit_lean_sources`, `build_proofs`, and `replay_local`. On a separate clean Windows checkout (`D:\Artin-Verification\JSP-000027`), `lake exe cache get` unpacked 8,907 cached Mathlib files (`0` missing), `lake exe audit_lean_sources --root .` verified all 9,112 Mathlib + 679 package Lean blobs (`0` mismatches/extras), and `lake build` succeeded on `ArtinFormalVerification`, `ArtinTwo.Assembly`, and sample `OAI` modules without recompiling Mathlib (full clean-checkout recompilation of all 1,081 `OAI` modules was not duplicated since sources match `/root/artin-4341` byte-for-byte).

The pure Lean scripts in `../scripts/` implement the dependency-ordered compiler run, source-stamped kernel-replay checks, Git-blob source audit, and statement/axiom checks.

## Formal dependency chain

The local base-2 theorem does not take ERH as an open parameter: `ArtinTwo.hooley_hypothesis` constructs the Hooley condition for each squarefree Kummer index from the imported universal ERH theorem, `conditional_two` applies the formal Hooley density theorem, and `artin_two_explicit` converts relative prime density to the exact `Li(x)` asymptotic using the prime number theorem. The saved target log prints the explicit count statement and reports only `[propext, Classical.choice, Quot.sound]` as axioms. The integrated all-base main target compiled with the same standard axioms. The combined replay passed for both targets.

## Fresh resumed run

The build resumed with source-and-dependency digest checks, reusing matching outputs and rebuilding stale ones. It completed 1,093 / 1,093 at 00:10 on 2026-12-15. One replay attempt reached 248 modules before its WSL session ended without an actionable checker diagnostic. A later four-process run ended without a checker failure report after recording 61 passes; a two-process replay resumed those entries and reached 72 passes before WSL restarted. Those source-matched results seeded the current single-checker resume above. The older replay had stopped at 33 / 946.
