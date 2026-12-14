import ArtinTwo.Definitions
import ArtinTwo.Elementary
import ArtinTwo.LogIntegral
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Definitions for Artin's Primitive Root Conjecture at Arbitrary Bases

Extends `ArtinTwo.Definitions` from base `2` to arbitrary integer bases `a : ℤ`,
defining the LMS/Hooley power correction factor, quadratic-cyclotomic entanglement
factor (including negative squarefree parts `b₀ < 0`), the canonical decomposition
invariants `signedSquarefreePart` and `maxOddExponent`, the unified exact density
`artinDensity a`, and the prime counting function `N a x`.
-/

noncomputable section

open scoped Classical BigOperators

namespace ArtinAllBases

open ArtinPrimitiveRootsConjecture

/-- The power correction factor for `a = b ^ m` with `m` odd:
`∏_{p ∣ m} p (p - 2) / (p^2 - p - 1)`. When `m = 1`, this equals `1`. -/
def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p : ℝ) * (p - 2 : ℝ) / ((p : ℝ) ^ 2 - p - 1)

/-- Squarefree part of a natural number `n`: product of primes `p` dividing `n` to an odd power
(or `0` when `n = 0`). -/
def natSquarefreePart (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

/-- The quadratic-cyclotomic entanglement factor for signed squarefree part `b₀ : ℤ`
and maximal odd exponent `m : ℕ`. Matches LMS Eq. (1.4) when `b₀ ≡ 1 [ZMOD 4]` and
equals `1` otherwise. -/
def entanglementFactor (b₀ : ℤ) (m : ℕ) : ℝ :=
  if b₀ ≡ 1 [ZMOD 4] then
    1 - (∏ p ∈ (b₀.natAbs.gcd m).primeFactors, 1 / (2 - p : ℝ)) *
      (∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ))
  else 1

/-- Natural-number form matching `FormalConjectures` / LMS Eq. (1.4) for `b : ℕ`. -/
def entanglementFactorNat (b m : ℕ) : ℝ :=
  1 - (∏ p ∈ ((natSquarefreePart b).gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ (natSquarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ))

/-- Signed squarefree part of `a : ℤ`: `a.sign * (natSquarefreePart a.natAbs : ℤ)`. -/
def signedSquarefreePart (a : ℤ) : ℤ :=
  a.sign * (natSquarefreePart a.natAbs : ℤ)

/-- Candidate exponents `1 ≤ m ≤ a.natAbs` such that `a` is an `m`-th power in `ℤ`. -/
def powerExponents (a : ℤ) : Finset ℕ :=
  (Finset.Icc 1 a.natAbs).filter (fun m => ∃ b : ℤ, b ^ m = a)

/-- Maximal exponent `m ≥ 1` with `∃ b : ℤ, b ^ m = a` (for `1 < a.natAbs`), or `1` otherwise. -/
def maxOddExponent (a : ℤ) : ℕ :=
  if h : (powerExponents a).Nonempty then (powerExponents a).max' h else 1

/-- Exact primitive-root density predicted by Artin, Hooley, and Lenstra–Moree–Stevenhagen
for every integer `a : ℤ`. -/
def artinDensity (a : ℤ) : ℝ :=
  if IsSquare a ∨ a = -1 then 0
  else ArtinConstant * powCorrectionFactor (maxOddExponent a) *
    entanglementFactor (signedSquarefreePart a) (maxOddExponent a)

/-- Count of primes `p ≤ x` for which `a` is a primitive root modulo `p`. -/
def N (a : ℤ) (x : ℝ) : ℕ :=
  ((Nat.primesLE ⌊x⌋₊).filter (fun p => orderOf (a : ZMod p) = p - 1)).card

@[simp]
lemma powCorrectionFactor_one : powCorrectionFactor 1 = 1 := by
  simp [powCorrectionFactor]

lemma entanglementFactor_of_not_modEq {b₀ : ℤ} {m : ℕ} (h : ¬ b₀ ≡ 1 [ZMOD 4]) :
    entanglementFactor b₀ m = 1 := by
  simp [entanglementFactor, h]

lemma entanglementFactor_of_modEq {b₀ : ℤ} {m : ℕ} (h : b₀ ≡ 1 [ZMOD 4]) :
    entanglementFactor b₀ m =
      1 - (∏ p ∈ (b₀.natAbs.gcd m).primeFactors, 1 / (2 - p : ℝ)) *
        (∏ p ∈ b₀.natAbs.primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)) := by
  simp [entanglementFactor, h]

lemma entanglementFactor_natCast {b m : ℕ} (hb : natSquarefreePart b ≡ 1 [MOD 4]) :
    entanglementFactor (natSquarefreePart b : ℤ) m = entanglementFactorNat b m := by
  have hmod : (natSquarefreePart b : ℤ) ≡ 1 [ZMOD 4] := by exact_mod_cast hb
  simp [entanglementFactor, entanglementFactorNat, hmod]

end ArtinAllBases
