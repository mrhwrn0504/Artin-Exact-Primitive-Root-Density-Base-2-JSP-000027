# Build and verification status

Latest observed checkpoint: 2026-12-15 Asia/Shanghai.

## Local run

- Lean: 4.34.1.
- Mathlib revision: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Dependency graph for the selected final target: 1,093 modules, comprising 1,081 OAI modules and 12 local modules.
- Successful source-stamped compiler outputs: 1,093 / 1,093; build exit code 0.
- A fresh byte comparison found all 17 local Lean files other than the experimental `ArtinTwo/GeneralBase.lean` identical to their staged replay copies. `GeneralBase.lean` is outside the compiled dependency closure.
- The final `ArtinTwo.artin_two_explicit` statement compiled. The target's axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appeared.
- The combined base-2 and all-base dependency-closure replay is running with 1,093 / 1,102 source-matched checkpoint passes; 9 modules remain and no failure log is present. It resumed from the prior base-2 checkpoints.
- The all-base candidate has been copied into `formalization/ArtinAllBases.lean` and `formalization/ArtinAllBases/`; all eight local Lean source files are byte-identical to the separately compiled and replayed candidate. The integrated main build compiled all 1,098 modules in its dependency graph: 1,090 matching outputs were reused, all 8 newly integrated modules compiled successfully, and there were 0 failures. The main target's axiom report lists only `[propext, Classical.choice, Quot.sound]`; the Examples root reports the same three axioms. An integrated source scan found no `sorry`, `admit`, or declared `axiom`.
- A separate GitHub-tree audit compared the staged Mathlib snapshot at `d13f23b723b8a846827a245b89c10fc7d3f11612` with all 9,112 Lean files in that pinned tree; every Git blob matched. It also matched all 679 Lean files across the eight Lake dependencies to their manifest-pinned commits after normalizing CRLF line endings. Only the generated, unimported `CacheNames.lean` helper was an extra Mathlib-side Lean file. See `scripts/audit_lean_sources.py` and `docs/PROVENANCE.md`.
- No full local claim of “proof verified” is made until the replay completes and the final audit is rechecked.

The compiler count refers to cached outputs matching the recorded source/dependency digest. The replay count refers to source-matched checkpoint passes. Neither is a proof-completion percentage.

## Audit results

1. **Build — PASS for both the base-2 target and integrated all-base target.** The original 1,093-module target closure compiled; the combined all-base build graph had 1,098 modules and exited 0 with 8 newly built modules and no failures.
2. **Kernel replay — IN PROGRESS.** The combined single-checker run is active; completion requires all 1,102 modules in the union of both target closures to pass with no failure log.
3. **Axiom audit — PASS at the compiled target.** `#print axioms ArtinTwo.artin_two_explicit` lists only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is reported. Reconfirm after the final replay.
4. **Statement audit — PASS.** `ArtinTwo.artin_two_explicit` counts primes \(p\le x\) with `orderOf (2 : ZMod p) = p - 1` and has the stated Euler product times \(\int_2^x dt/\log t\). The compiled pretty-printed theorem was checked against these definitions.
5. **Upstream provenance — PASS for the pinned inputs.** A fresh byte-level Git-blob comparison found all 1,081 OAI modules in `erh-deps.json` match their pinned blobs at OpenAI/math commit `0a7d702ba75db81ba09de7600adeefcd637588c1`; replay preflight also validated source/dependency stamps at the recorded Lean and Mathlib revisions. `FromERH.lean` specializes the pinned theorem `OAI.NumberTheory.ERH.extended_riemann_hypothesis` to each Kummer splitting field; that theorem's formal statement quantifies over every analytic continuation agreeing with the Dedekind zeta series for `Re(s)>1`, and asserts the critical-strip zero condition. The independently published MIT and Waterloo reports record successful independent checks of the upstream ERH formal development. This verifies the imported formal dependency and its stated target, not by itself the local Artin assembly or the paper's human mathematical exposition.
6. **JSP-000027 scope — all-base target compiles; integrated replay pending.** The official problem asks for every admissible base. The newly integrated `ArtinAllBases.artin_all_valid_bases` target compiled in the main build with only the three standard Lean axioms. The combined dependency closure is now under replay and must finish before this counts as locally verified.

The scripts in `../scripts/` implement the dependency-ordered compiler run and source-stamped kernel-replay checks in the original Linux/WSL setup.

## Formal dependency chain

The local base-2 theorem does not take ERH as an open parameter: `ArtinTwo.hooley_hypothesis` constructs the Hooley condition for each squarefree Kummer index from the imported universal ERH theorem, `conditional_two` applies the formal Hooley density theorem, and `artin_two_explicit` converts relative prime density to the exact `Li(x)` asymptotic using the prime number theorem. The saved target log prints the explicit count statement and reports only `[propext, Classical.choice, Quot.sound]` as axioms. The integrated all-base main target has also compiled with that same standard-axiom set; the all-base dependency closure and the remaining base-2 closure still need kernel replay.

## Fresh resumed run

The build resumed with source-and-dependency digest checks, reusing matching outputs and rebuilding stale ones. It completed 1,093 / 1,093 at 00:10 on 2026-12-15. One replay attempt reached 248 modules before its WSL session ended without an actionable checker diagnostic. A later four-process run ended without a checker failure report after recording 61 passes; a two-process replay resumed those entries and reached 72 passes before WSL restarted. Those source-matched results seeded the current single-checker resume above. The older replay had stopped at 33 / 946.
