# Build and verification status

Snapshot time: 2026-12-14 21:00 Asia/Shanghai.

## Local run

- Lean: 4.34.1.
- Mathlib revision: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Dependency graph for the selected final target: 1,093 modules, comprising 1,081 OAI modules and 12 local modules.
- Successful source-stamped compiler outputs observed: 946 / 1,093.
- Remaining at the snapshot: 147 modules.
- The Hooley conditional chain had compiled.
- The final unconditional `ArtinTwo.artin_two_explicit` build had not yet completed.
- Full dependency-closure `leanchecker` replay had not yet completed.
- No full local claim of “proof verified” is made.

The count refers to successful cached compiler outputs matching the recorded source/dependency digest. It is a build-progress count, not a proof-completion percentage. The running build may have advanced after this snapshot.

## Required completion checks

1. Build all modules in the final target dependency closure.
2. Run `leanchecker` over the final theorem's full dependency closure.
3. Inspect `#print axioms ArtinTwo.artin_two_explicit`; allow only expected Lean logical axioms and confirm no `sorryAx`.
4. Audit that the final statement counts exactly primes \(p\le x\) with \(\operatorname{ord}_p(2)=p-1\) and uses the specified Artin constant and offset logarithmic integral.

The scripts in `../scripts/` implement the dependency-ordered compiler run and source-stamped kernel-replay checks in the original Linux/WSL setup.

## Fresh resumed run

At 2026-12-14 21:50 Asia/Shanghai, a resumed source-and-dependency digest check had reached 626 / 1,093 successful or reused modules. The runner was still active, compiling `OAI.Probability.Perceptron.Variational.BcfEvalRingHom`. It began by reusing current matching artifacts and rebuilding modules whose stamps did not match. This supersedes the 946 / 1,093 historical snapshot as the current verification status. The earlier kernel replay stopped at 33 / 946; a full replay against the current dependency closure remains pending.
