# JSP-000027 — Artin primitive-root density for base 2

**Status: work in progress. This repository does not contain a completed proof of the exact density conjecture.**

## Target

The target is the unconditional asymptotic
\[
N_2(x) \sim A\operatorname{Li}(x),\qquad
A=\prod_{q\ \mathrm{prime}}\left(1-\frac{1}{q(q-1)}\right),
\]
where \(N_2(x)\) counts primes \(p\le x\) for which 2 is a primitive root modulo \(p\).

## What this snapshot contains

`formalization-source.zip` contains the Lean sources from the local project snapshot: the ArtinTwo modules, the ERH/Hooley source tree, and the top-level bridge and project files. Build outputs, local Mathlib checkout, caches, and machine-specific logs are excluded.

The local project has a conditional Hooley chain and a bridge from a universal ERH statement. The final density result still depends on completing and checking the full ERH-to-Hooley integration. The final unconditional theorem has **not** been verified as a complete Lean build in this snapshot. A theorem declaration in source or a partial module build is not evidence that the whole target theorem is complete.

## Reproduction status

The source snapshot includes the local `lakefile.lean` and `lean-toolchain`, but its Lake configuration refers to a local Mathlib checkout that is not bundled here. A clean, pinned, standalone Lake setup and full kernel replay remain to be completed. Please treat this repository as research material, not as a verified formal proof.

The local integrated build had not reached a confirmed full build of all 1,093 jobs at the time this snapshot was assembled. Separately, the conditional Hooley modules were reported built, with their stated Hooley hypothesis still assumed.

## Scope and attribution

This is a Lean formalization effort for the **density** statement at base 2. It is separate from the infinitude-form submission in [TheJustinSunPrize/awards PR #4970](https://github.com/TheJustinSunPrize/awards/pull/4970), which points to a different repository and author. No authorship or verification status from that submission is claimed here.

The archive includes upstream OAI Lean sources and adapted/project files. Preserve all source-file notices and verify the applicable upstream licenses before redistribution. This repository does not assert a single license over all included material.

## Next verification milestones

1. Provide a clean Lake configuration with pinned dependencies and documented upstream provenance.
2. Complete the integrated build for every required module.
3. Replay the final theorem through Lean's kernel and record its axioms.
4. Audit the exact target statement and every dependency assumption.
