# Source and attribution

## OpenAI ERH dependency

The ERH source tree was collected from `openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The source manifest `erh-deps.json` pins the imported modules and Git blob hashes. The local runner also pins Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Andrew Sutherland's [MIT verification page](https://math.mit.edu/~drew/erh/) and Michael Rubinstein's [Waterloo independent check](https://mrubinst.github.io/openai-erh-lean-check/) report successful checks of the pinned OpenAI ERH development. Rubinstein records compilation and kernel replay of all 1,083 upstream modules, the three standard Lean axioms for the target theorems, successful Comparator checks, and a manual read of the target statements. These checks support the upstream formal ERH component; they do not verify this repository's Artin statement, Hooley integration, or final theorem assembly.


## Rechecked Mathlib source snapshot (2026-12-15)

Because the staged Mathlib tree has no Git metadata, the local revision label alone is not evidence of source identity. I checked the full GitHub recursive tree at Mathlib4 commit `d13f23b723b8a846827a245b89c10fc7d3f11612` against the staged Lean sources using Git blob SHA-1s. All 9,112 pinned Mathlib Lean files matched, with no missing files or hash mismatches. The only local extra was `CacheNames.lean`, a cache helper not imported by the Mathlib Lean source tree.

The eight Lake packages in Mathlib's `lake-manifest.json` were checked against each package's pinned Git revision. After normalizing only CRLF line endings, all 679 Lean files across those packages matched their pinned Git blobs; there were no missing files, extras, or content mismatches. The repeatable network-backed check is `lake exe audit_lean_sources --root .` (from `formalization/`, implemented in pure Lean 4 in `scripts/audit_lean_sources.lean`). It checks Lean source files only; the Lean toolchain is separately pinned by `lean-toolchain` and verified by the replay runner.

## Artin statement and Hooley inputs

The Artin statement and base definitions were adapted from the [Google DeepMind Formal Conjectures repository](https://github.com/google-deepmind/formal-conjectures), with source notices retained in the Lean files. The finite-sieve reduction source is attributed in-file to the Open Math Agents reduction and its credited contributors. The H1/H2 Hooley material is adapted from cited formalization sources. See `upstream-sources.json` and the headers of each source file for pinned hashes and detailed notices.

## Scope

The original local target was the exact density at base 2. An all-valid-integer-base formalization candidate has since been added under `formalization/ArtinAllBases*`, reusing the pinned ERH dependency and generalizing the Kummer, entanglement, and tail arguments. The candidate's separate source build and replay logs passed. Its integrated Lean files are byte-identical, the all-base main target compiled with only standard axioms, and the combined repository dependency closure passed source-stamped kernel replay for all 1,102 modules with no failures. OpenAI's separate Artin-related infinitude result is not this exact-density theorem.

## JSP-000027 submission scope (checked 2026-12-15)

The official [JSP participation rules](https://www.hejustinsun.com/prize/participation) accept only complete solutions to the original problem and complete Lean proofs; they explicitly exclude special cases and partial progress. The current [JSP-000027 catalog entry](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0001-0100.md#L646-L664) asks for infinitude for every fixed integer base other than \(-1\) and perfect squares. It records an OpenAI complete-solution claim, independent mathematical review pending, `Lean proof: No`, and `Eligible to claim: No`; the catalog review says the sharper density formula is not established or credited as solved.

The integrated all-base target states the original JSP-000027 scope and has passed the combined 1,102-module source-stamped kernel replay in `/root/artin-4341`. Standard clean-checkout reproduction via `formalization/lakefile.lean`, `formalization/lake-manifest.json`, and `lake exe cache get` is now configured and tested at the Mathlib/Lake cache and core-target boundary (`scripts/audit_lean_sources.lean` verified 9,112 Mathlib + 679 dependency Lean files with zero mismatches or extras). The human-readable manuscript (`paper/main.tex`, whose compiled `paper/main.pdf` predates the final status-text sync since no TeX compiler is installed locally) remains subject to independent mathematical review. Lean replay verifies the encoded theorem and dependencies, while the prose proof and upstream ERH/Mathlib semantic correspondence require their own review.

No blanket license is asserted over the combined archive. Preserve each source file's notice and review applicable licenses before redistribution.
