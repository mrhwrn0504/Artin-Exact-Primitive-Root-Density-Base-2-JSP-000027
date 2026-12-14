# Source and attribution

## OpenAI ERH dependency

The ERH source tree was collected from `openai/math` at commit `0a7d702ba75db81ba09de7600adeefcd637588c1`. The source manifest `erh-deps.json` pins the imported modules and Git blob hashes. The local runner also pins Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Andrew Sutherland's independent [ERH verification page](https://math.mit.edu/~drew/erh/) reports successful checks of the OpenAI ERH challenge modules and their dependencies at the same Lean and Mathlib revisions. This is independent support for that upstream ERH component. It does not verify this repository's Artin statement, Hooley integration, or final theorem assembly.

## Artin statement and Hooley inputs

The Artin statement and base definitions were adapted from the [Google DeepMind Formal Conjectures repository](https://github.com/google-deepmind/formal-conjectures), with source notices retained in the Lean files. The finite-sieve reduction source is attributed in-file to the Open Math Agents reduction and its credited contributors. The H1/H2 Hooley material is adapted from cited formalization sources. See `upstream-sources.json` and the headers of each source file for pinned hashes and detailed notices.

## Scope

The target here is the exact density at base 2. OpenAI's separate Artin-related infinitude result is not the exact-density theorem. This project assembles the exact-density route from the conditional Hooley theorem and the ERH dependency, subject to successful local compilation and kernel replay.

No blanket license is asserted over the combined archive. Preserve each source file's notice and review applicable licenses before redistribution.
