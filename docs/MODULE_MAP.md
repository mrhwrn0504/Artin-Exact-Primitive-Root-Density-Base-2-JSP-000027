# Artin base-two proof-chain map

The local files below are arranged by role. The theorem statements and imports are in the corresponding files under `formalization/`.

| Module | Role |
| --- | --- |
| `ArtinTwo/Definitions.lean` | Artin constant, primitive-root set, and ERH/Hooley predicates |
| `ArtinTwo/Elementary.lean` | Arithmetic hypotheses for the base 2 case and positivity of Artin's constant |
| `ArtinTwo/Finite.lean` | Finite Kummer/Chebotarev contribution used by Hooley's sieve |
| `ArtinTwo/Tail.lean` | ERH-based tail estimate |
| `ArtinTwo/Hooley.lean` | Combines the finite and tail inputs into the conditional density theorem |
| `ArtinTwo/FromERH.lean` | Specializes the universal Dedekind-zeta ERH theorem to the required splitting fields |
| `ArtinTwo/PrimeLimit.lean` | Derives the real-variable prime-number asymptotic from the splitting-density result for (X) |
| `ArtinTwo/LogIntegral.lean` | Defines \(\operatorname{Li}(x)=\int_2^x dt/\log t\) and proves its asymptotic |
| `ArtinTwo/Counting.lean` | Connects relative prime density to the inclusive count \(N_2(x)\) |
| `ArtinTwo/Assembly.lean` | Generic assembly theorem parameterized by H1, H2, ERH, and the prime-number asymptotic |
| `ArtinTwo/Conditional.lean` | Exact-density checkpoint under the Hooley hypothesis |
| `ArtinTwo.lean` | Intended unconditional base-two theorem and explicit target statement |
| `ArtinAllBases/Definitions.lean` | Signed squarefree part, maximal odd power, exact density coefficient, and general count |
| `ArtinAllBases/BaseDecomposition.lean` | Degenerate cases, canonical decomposition, and positivity of the general density |
| `ArtinAllBases/KummerGeneral.lean` | General Kummer degree and signed cyclotomic quadratic criterion |
| `ArtinAllBases/FiniteGeneral.lean` | Finite-level density, marked sieve, entanglement correction, and limiting Euler product |
| `ArtinAllBases/TailGeneral.lean` | General-base small, middle, and large Hooley tail bounds |
| `ArtinAllBases/CountingGeneral.lean` | General relative-density to `Li(x)` asymptotic conversion |
| `ArtinAllBases.lean` | Candidate all-valid-integer-base exact-density theorem and specializations |
| `ArtinAllBases/Examples.lean` | Concrete checks for positive, negative, power, and degenerate bases |

## Logical chain

`Finite + Tail → Hooley conditional density`; the universal ERH theorem supplies Hooley's hypothesis; the prime-number asymptotic and logarithmic-integral estimates convert relative density to the requested count asymptotic.

For all valid integer bases, `BaseDecomposition + KummerGeneral + FiniteGeneral + TailGeneral + CountingGeneral → ArtinAllBases`. These files are now in the main source tree. The integrated targets and examples module compiled and passed the combined 1,102-module source-stamped `leanchecker -v` replay in `/root/artin-4341` (`scripts/replay_local.lean --check-only`), and standalone statement/axiom checks pass via `scripts/statement_audit.lean` with only the three standard Lean axioms. (`ArtinTwo/GeneralBase.lean` remains an earlier non-closure experiment.)

A successful compile of a single module does not by itself establish that the entire chain builds or that the final statement matches the intended mathematical claim. See [BUILD_STATUS.md](BUILD_STATUS.md).
