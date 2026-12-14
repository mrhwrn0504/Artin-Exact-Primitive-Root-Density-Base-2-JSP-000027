# Artin base-two proof-chain map

The local files below are arranged by role. The exact theorem statements and imports are in `formalization-source.zip`.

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

## Logical chain

`Finite + Tail → Hooley conditional density`; the universal ERH theorem supplies Hooley's hypothesis; the prime-number asymptotic and logarithmic-integral estimates convert relative density to the requested count asymptotic.

A successful compile of a single module does not by itself establish that the entire chain builds or that the final statement matches the intended mathematical claim. See [BUILD_STATUS.md](BUILD_STATUS.md).
