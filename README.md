# Artin 原根精确密度猜想（底数 2）：Lean 形式化研究进展 / Artin's Exact Primitive-Root Density Conjecture at Base Two: A Lean Formalization in Progress

**Status: work in progress. The unconditional exact-density theorem has not yet completed its local full build and kernel replay.**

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

The earlier 21:00 snapshot recorded 946 of 1,093 successful module builds. A fresh source-and-dependency digest check reached 626 of 1,093 at 21:50 on 2026-12-14 and was still running, reusing matching outputs and rebuilding stale ones. See [the build status](docs/BUILD_STATUS.md). The conditional Hooley chain has compiled; the final unconditional theorem and full dependency-closure kernel replay remain incomplete.

An independent external verification page reports successful checks of the pinned OpenAI ERH module family. That supports the upstream ERH component; it does not verify this repository's final Artin assembly. See [the provenance notes](docs/PROVENANCE.md).

Please do not describe this repository as a completed, locally verified proof until the complete build, kernel replay, axiom report, and statement audit have passed.

## Reproduction notes

The project pins Lean 4.34.1 and the Mathlib revision recorded in the source manifest. The build helper expects a Linux/WSL workspace with the source tree and Mathlib dependencies staged. See [scripts/README.md](scripts/README.md). This repository does not bundle Mathlib or compiled artifacts.

## Scope and attribution

This is a formalization effort for the **exact density** statement at base 2. It is separate from the infinitude-form submission linked in [TheJustinSunPrize/awards PR #4970](https://github.com/TheJustinSunPrize/awards/pull/4970). No authorship or verification status from that submission is claimed here.

The archive contains upstream OAI Lean sources and adapted project sources. Source-file notices and applicable upstream licenses remain in force. This repository does not assert a single license over all included material.
