# Artin's Exact Primitive-Root Density Conjecture (JSP-000027)

**Status: work in progress. The target dependency closure compiles; full local kernel replay is still underway.**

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
- `scripts/` — dependency-ordered build and kernel-replay helpers.
- `paper/main.tex` and `paper/main.pdf` — bilingual LaTeX draft and its compiled reading copy; neither claims the theorem is complete.

The source tree is unpacked from the pinned snapshot. Generated build outputs, Mathlib checkout/cache files, and machine-specific logs are excluded. The local modules are grouped under `ArtinTwo/`; upstream ERH modules retain their `OAI/` namespace.

## Current verification status

The latest build and replay counts, source stamps, theorem audit, and remaining verification gates are maintained in [docs/BUILD_STATUS.md](docs/BUILD_STATUS.md). Do not describe this repository as a completed, locally verified proof until the full replay and final audit pass.

See [the provenance notes](docs/PROVENANCE.md) for upstream source pins, attribution, and the scope of external ERH checks.

An all-valid-integer-base extension is included in `formalization/ArtinAllBases.lean` and `formalization/ArtinAllBases/`. Its build, axiom, and replay status is tracked in [docs/BUILD_STATUS.md](docs/BUILD_STATUS.md). `formalization/ArtinTwo/GeneralBase.lean` remains an earlier generic-constant experiment.

## Reproduction notes

The project pins Lean 4.34.1 and the Mathlib revision recorded in the source manifest. The build helper expects a Linux/WSL workspace with the source tree and Mathlib dependencies staged. See [scripts/README.md](scripts/README.md). This repository does not bundle Mathlib or compiled artifacts.

## Scope and attribution

The original target is the **exact density** statement at base 2; the repository now also contains an all-admissible-integer-base extension. The all-base target is compiled, while the combined dependency replay remains in progress. This project is separate from the infinitude-form submission linked in [TheJustinSunPrize/awards PR #4970](https://github.com/TheJustinSunPrize/awards/pull/4970). No authorship or verification status from that submission is claimed here.

The archive contains upstream OAI Lean sources and adapted project sources. Source-file notices and applicable upstream licenses remain in force. This repository does not assert a single license over all included material.
