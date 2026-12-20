# Artin's Exact Primitive-Root Density Conjecture (JSP-000027)

**Status: All 1,102 modules in the selected dependency closure compiled and passed source-stamped kernel replay in `/root/artin-4341`; standard `Lake` manifest reproduction (`lake exe cache get` + `lake build`) is configured and tested in a clean checkout. Independent JSP mathematical review remains pending.**

## Target

Prove the base-two case of Artin's primitive-root conjecture,

\[
N_2(x) \sim A\,\operatorname{Li}(x), \qquad
A=\prod_{q\ \mathrm{prime}}\left(1-\frac{1}{q(q-1)}\right),
\]

where \(N_2(x)\) counts primes \(p\le x\) for which 2 is a primitive root modulo \(p\), and \(\operatorname{Li}(x)=\int_2^x dt/\log t\).

## Repository layout

- `formalization/` — unpacked, browsable Lean source tree with local Artin and upstream OAI modules.
- `docs/MODULE_MAP.md` — proof-chain map for the local Artin modules.
- `docs/BUILD_STATUS.md` — dated local build and verification status.
- `docs/PROVENANCE.md` — source, revision, and attribution notes.
- `scripts/` — pure Lean 4 build, kernel-replay, source-audit, and statement-audit helpers (`ArtinTools/`, `build_proofs.lean`, `replay_local.lean`, `audit_lean_sources.lean`, `statement_audit.lean`).
- `paper/main.tex` and `paper/main.pdf` — bilingual LaTeX manuscript and compiled reading copy.

The source tree is unpacked from the pinned snapshot. Generated build outputs, Mathlib checkout/cache files, and machine-specific logs are excluded. The local modules are grouped under `ArtinTwo/`; upstream ERH modules retain their `OAI/` namespace.

## Current verification status

The 1,102-module combined dependency closure passed source-stamped kernel replay (`lake exe replay_local -- --check-only`), and all target theorems list only the three standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). A clean-checkout `Lake` reproduction path using the pinned Git Mathlib manifest and `lake exe cache get` has also been configured and tested; remaining details are maintained in [docs/BUILD_STATUS.md](docs/BUILD_STATUS.md).

See [the provenance notes](docs/PROVENANCE.md) for upstream source pins, attribution, and the scope of external ERH checks.

An all-valid-integer-base extension is included in `formalization/ArtinAllBases.lean` and `formalization/ArtinAllBases/`. Its build, axiom, and replay status is tracked in [docs/BUILD_STATUS.md](docs/BUILD_STATUS.md). `formalization/ArtinTwo/GeneralBase.lean` remains an earlier generic-constant experiment outside the replay closure.

## Reproduction notes

The project pins Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` in [`formalization/lakefile.lean`](formalization/lakefile.lean) and [`formalization/lake-manifest.json`](formalization/lake-manifest.json). From `formalization/`, a clean checkout can run `lake exe cache get` followed by `lake build` (building `ArtinFormalVerification`, `ArtinTwo`, and `ArtinAllBases` as default targets without recompiling Mathlib). See [scripts/README.md](scripts/README.md). This repository does not bundle Mathlib or compiled artifacts.

## Scope and attribution

The original target is the **exact density** statement at base 2; the repository also contains an all-admissible-integer-base extension. Both targets compiled, and the 1,102-module combined dependency replay passed. Independent mathematical peer review and the official JSP review remain pending. This project is separate from the infinitude-form submission linked in [TheJustinSunPrize/awards PR #4970](https://github.com/TheJustinSunPrize/awards/pull/4970). No authorship or verification status from that submission is claimed here.

The archive contains upstream OAI Lean sources and adapted project sources. Source-file notices and applicable upstream licenses remain in force. This repository does not assert a single license over all included material.
