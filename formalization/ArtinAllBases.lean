import ArtinTwo.FromERH
import ArtinAllBases.FiniteGeneral
import ArtinAllBases.TailGeneral
import ArtinAllBases.CountingGeneral

/-!
# Artin's Exact Primitive-Root Density Conjecture for All Valid Integer Bases

Extends `ArtinTwo` from base `2` to EVERY integer base `a : ℤ`:
- `artin_all_valid_bases`: for every `a : ℤ` with `¬ IsSquare a ∧ a ≠ -1`,
  `0 < artinDensity a`, `(S a).HasDensity (artinDensity a) {p | p.Prime}`, and
  `(fun x : ℝ => (N a x : ℝ)) ~[atTop] (fun x => artinDensity a * ArtinTwo.Li x)`.
- `artin_all_integers`: classifies every `a : ℤ` (positive exact density for valid bases,
  density `0` for squares and `-1`).
- Explicit specialized theorems covering all four Hooley/LMS classes:
  generic (`a₀ ≢ 1 [ZMOD 4]`, `m = 1`), non-power `a₀ ≡ 1 [ZMOD 4]`,
  odd power `b₀ ≢ 1 [ZMOD 4]`, and odd power `b₀ ≡ 1 [ZMOD 4]` (for both positive and negative `a`).
-/

noncomputable section

open Filter Asymptotics ArtinPrimitiveRootsConjecture
open scoped Topology Classical

namespace ArtinAllBases

open OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1

/-- Conditional Hooley density theorem for ANY valid base `a : ℤ` (`¬ IsSquare a ∧ a ≠ -1`)
given its canonical decomposition `a = b ^ m` (`Odd m`, `b` not a power, `b = b₀ * s ^ 2`). -/
theorem conditional_density_of_decomposition {a b b₀ s : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare a) (hne : a ≠ -1)
    (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hbs : b = b₀ * s ^ 2) (hsq : Squarefree b₀)
    (hRH : HooleyHypothesis a) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b₀ m)
      {p | p.Prime} := by
  let F (P : Finset Nat.Primes) : Set ℕ := {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
    ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}
  let T (P : Finset Nat.Primes) : Set ℕ := {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
    ∃ q : Nat.Primes, q ∉ P ∧ q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1}
  apply FiniteGeneral.relative_sieve_eventually {p : ℕ | p.Prime} (S a) F T atTop
    (fun P => (∏ q ∈ P, (1 - FiniteGeneral.sieveWeight m q)) * entanglementFactor b₀ m)
    (ArtinConstant * powCorrectionFactor m * entanglementFactor b₀ m)
  · intro P p hp
    obtain ⟨hp, gen⟩ := hp
    obtain ⟨nz, criterion⟩ := (generator_iff p a hp).mp gen
    exact ⟨hp, nz, fun q _ => criterion q⟩
  · intro P p hp
    obtain ⟨hp, nz, small⟩ := hp
    by_cases h : ∀ q : Nat.Primes, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1
    · exact Or.inl ⟨hp, (generator_iff p a hp).mpr ⟨nz, h⟩⟩
    · push Not at h
      obtain ⟨q, hd, he⟩ := h
      exact Or.inr ⟨hp, nz, q, (fun mem => small q mem hd he), hd, he⟩
  · exact FiniteGeneral.finite_level_density_general hnsq ha hm1 hmodd hnp hbs hsq
  · exact FiniteGeneral.tendsto_finite_density_general hmodd b₀
  · exact TailGeneral.tail_partialDensity_general hnsq hne ha hm1 hnp hRH

/-- Main theorem for ALL valid integer bases `a : ℤ` (`¬ IsSquare a ∧ a ≠ -1`):
strictly positive exact density, relative prime density, and `Li(x)` prime-counting asymptotic. -/
theorem artin_all_valid_bases (a : ℤ) (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    0 < artinDensity a ∧
    (S a).HasDensity (artinDensity a) {p | p.Prime} ∧
    (fun x : ℝ => (N a x : ℝ)) ~[atTop] (fun x => artinDensity a * ArtinTwo.Li x) := by
  have hpos : 0 < artinDensity a := artinDensity_pos hnsq hne
  obtain ⟨b, b₀, s, hm1, hmodd, ha, hnp, hbs, hb₀eq, hsq, _, _⟩ :=
    canonical_decomposition hnsq hne
  have hden_eq : artinDensity a =
      ArtinConstant * powCorrectionFactor (maxOddExponent a) * entanglementFactor b₀ (maxOddExponent a) := by
    have hdef : artinDensity a =
        ArtinConstant * powCorrectionFactor (maxOddExponent a) *
          entanglementFactor (signedSquarefreePart a) (maxOddExponent a) := by
      simp [artinDensity, hnsq, hne]
    rw [hdef, ← hb₀eq]
  have hdens : (S a).HasDensity (artinDensity a) {p | p.Prime} := by
    rw [hden_eq]
    exact conditional_density_of_decomposition hnsq hne ha hm1 hmodd hnp hbs hsq
      (ArtinTwo.hooley_hypothesis a)
  exact ⟨hpos, hdens, asymptotic_from_density_general hpos hdens⟩

/-- Complete classification for EVERY integer `a : ℤ`. -/
theorem artin_all_integers (a : ℤ) :
    (S a).HasDensity (artinDensity a) {p | p.Prime} ∧
    (0 < artinDensity a ↔ ¬ IsSquare a ∧ a ≠ -1) := by
  refine ⟨?_, artinDensity_pos_iff a⟩
  by_cases hc : IsSquare a ∨ a = -1
  · simp only [artinDensity, hc, ↓reduceIte]
    exact density_zero_of_isSquare_or_neg_one hc
  · have hnsq : ¬ IsSquare a := fun h => hc (Or.inl h)
    have hne : a ≠ -1 := fun h => hc (Or.inr h)
    exact (artin_all_valid_bases a hnsq hne).2.1

/-- Case 1 (generic non-power, `a₀ ≢ 1 [ZMOD 4]`). -/
theorem artin_generic (a a₀ b : ℤ) (ha : a = a₀ * b ^ 2)
    (hn : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m)
    (hs : Squarefree a₀) (hd : ¬ a₀ ≡ 1 [ZMOD 4]) :
    (S a).HasDensity ArtinConstant {p | p.Prime} := by
  have hnsq : ¬ IsSquare a := by
    rintro ⟨r, rfl⟩
    exact hn r 2 (by decide) (sq r).symm
  have hne : a ≠ -1 := by
    rintro rfl
    exact hn (-1) 3 (by decide) (by norm_num)
  have hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → a ≠ v ^ u := fun v u hu => hn v u hu.ne'
  have hdens := conditional_density_of_decomposition hnsq hne (pow_one a).symm
    le_rfl (Nat.odd_iff.mpr rfl) hnp ha hs (ArtinTwo.hooley_hypothesis a)
  simpa [powCorrectionFactor_one, entanglementFactor_of_not_modEq hd] using hdens

/-- Case 2 (non-power with `a₀ ≡ 1 [ZMOD 4]`, including negative bases such as `-3`, `-7`). -/
theorem artin_non_power_modeq_one (a a₀ b : ℤ) (ha : a = a₀ * b ^ 2)
    (hn : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m)
    (hs : Squarefree a₀) (_hd : a₀ ≡ 1 [ZMOD 4]) :
    (S a).HasDensity (ArtinConstant * entanglementFactor a₀ 1) {p | p.Prime} := by
  have hnsq : ¬ IsSquare a := by
    rintro ⟨r, rfl⟩
    exact hn r 2 (by decide) (sq r).symm
  have hne : a ≠ -1 := by
    rintro rfl
    exact hn (-1) 3 (by decide) (by norm_num)
  have hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → a ≠ v ^ u := fun v u hu => hn v u hu.ne'
  have hdens := conditional_density_of_decomposition hnsq hne (pow_one a).symm
    le_rfl (Nat.odd_iff.mpr rfl) hnp ha hs (ArtinTwo.hooley_hypothesis a)
  simpa [powCorrectionFactor_one] using hdens

theorem valid_of_odd_pow_nonpow {a b : ℤ} {m : ℕ}
    (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u) :
    ¬ IsSquare a ∧ a ≠ -1 := by
  have hm0 : m ≠ 0 := by omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hnp 0 2 (by decide) (by simp)
  have hnsq : ¬ IsSquare a := by
    rintro ⟨r, hr⟩
    have hb_abs_sq : IsSquare b.natAbs := by
      have hn_abs : b.natAbs ^ m = r.natAbs ^ 2 := by
        have := congrArg Int.natAbs (ha.symm.trans (hr.trans (sq r).symm))
        simpa [Int.natAbs_pow] using this
      have hex : ∀ p, 2 ∣ b.natAbs.factorization p := by
        intro p
        have he := congrArg (fun k : ℕ => k.factorization p) hn_abs
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
        have h2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h))
        exact h2m.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 2 _)
      let w := ∏ p ∈ b.natAbs.primeFactors, p ^ (b.natAbs.factorization p / 2)
      refine ⟨w, ?_⟩
      rw [← sq, ← Finset.prod_pow]
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hb0)]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, Nat.div_mul_cancel (hex p)]
    have hpos : 0 ≤ b := by
      rcases le_or_gt 0 b with h | h
      · exact h
      · have hneg : b ^ m < 0 := hmodd.pow_neg h
        have hnonneg : 0 ≤ r * r := mul_self_nonneg r
        linarith [ha, hr]
    obtain ⟨w, hw⟩ := hb_abs_sq
    exact hnp (w : ℤ) 2 (by decide) (by
      have hnat : (w : ℤ) ^ 2 = (b.natAbs : ℤ) := by
        exact_mod_cast (show w ^ 2 = b.natAbs by rw [sq, ← hw])
      rw [hnat, Int.natAbs_of_nonneg hpos])
  have hne : a ≠ -1 := by
    intro h1
    have hpow : b.natAbs ^ m = 1 := by
      have := congrArg Int.natAbs (ha.symm.trans h1)
      simpa [Int.natAbs_pow] using this
    have hbabs : b.natAbs = 1 := by
      by_contra hne1
      rcases Nat.eq_zero_or_pos b.natAbs with h0 | hpos
      · rw [h0, zero_pow hm0] at hpow; omega
      · have h1 : 1 < b.natAbs ^ m := one_lt_pow₀ (by omega) hm0
        omega
    rcases (by simpa [hbabs] using Int.natAbs_eq b : b = 1 ∨ b = -1) with rfl | rfl
    · exact hnp 1 2 (by decide) (by norm_num)
    · exact hnp (-1) 3 (by decide) (by norm_num)
  exact ⟨hnsq, hne⟩

/-- Case 3 (odd power `a = b ^ m`, `b₀ ≢ 1 [ZMOD 4]`, allowing negative `b : ℤ`). -/
theorem artin_odd_power_not_modeq_one (a b b₀ s : ℤ) (m : ℕ)
    (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hbs : b = b₀ * s ^ 2) (hs : Squarefree b₀) (hd : ¬ b₀ ≡ 1 [ZMOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} := by
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow ha hm1 hmodd hnp
  have hdens := conditional_density_of_decomposition hnsq hne ha hm1 hmodd hnp hbs hs
    (ArtinTwo.hooley_hypothesis a)
  simpa [entanglementFactor_of_not_modEq hd] using hdens

/-- Case 4 (odd power `a = b ^ m`, `b₀ ≡ 1 [ZMOD 4]`, allowing negative `b : ℤ`). -/
theorem artin_odd_power_modeq_one (a b b₀ s : ℤ) (m : ℕ)
    (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hbs : b = b₀ * s ^ 2) (hs : Squarefree b₀) (_hd : b₀ ≡ 1 [ZMOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactor b₀ m)
      {p | p.Prime} := by
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow ha hm1 hmodd hnp
  exact conditional_density_of_decomposition hnsq hne ha hm1 hmodd hnp hbs hs
    (ArtinTwo.hooley_hypothesis a)

/-- Specialization recovering the `FormalConjectures` power statement (`b : ℕ`, `b₀ ≡ 1 [MOD 4]`). -/
theorem artin_nat_odd_power_modeq_one (a m b : ℕ)
    (ha : a = b ^ m) (hb : ∀ u v : ℕ, 1 < u → b ≠ v ^ u)
    (hm1 : 1 < m) (hm2 : Odd m) (hb' : natSquarefreePart b ≡ 1 [MOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m * entanglementFactorNat b m)
      {p | p.Prime} := by
  have hb0 : b ≠ 0 := by simpa using hb 2 0 (by decide)
  obtain ⟨s, _, hs⟩ := nat_sq_mul_squarefreePart b hb0
  have hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → (b : ℤ) ≠ v ^ u := by
    intro v u hu hv
    apply hb u v.natAbs hu
    have := congrArg Int.natAbs hv
    simpa only [Int.natAbs_natCast, Int.natAbs_pow] using this
  have hsq : Squarefree (natSquarefreePart b : ℤ) :=
    Int.squarefree_natCast.mpr (squarefree_natSquarefreePart hb0)
  have hd : (natSquarefreePart b : ℤ) ≡ 1 [ZMOD 4] := by exact_mod_cast hb'
  have hbs : (b : ℤ) = (natSquarefreePart b : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast hs
  have ha' : (a : ℤ) = (b : ℤ) ^ m := by exact_mod_cast ha
  have h := artin_odd_power_modeq_one (a : ℤ) (b : ℤ) (natSquarefreePart b : ℤ) (s : ℤ) m
    ha' hm1.le hm2 hnp hbs hsq hd
  rwa [entanglementFactor_natCast hb'] at h

/-- Explicit prime-counting `Li(x)` asymptotic for ALL valid bases `a : ℤ`. -/
theorem artin_all_valid_bases_explicit (a : ℤ) (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    (fun x : ℝ => (((Nat.primesLE ⌊x⌋₊).filter
      (fun p => orderOf (a : ZMod p) = p - 1)).card : ℝ)) ~[atTop]
    (fun x => artinDensity a * ∫ t in (2 : ℝ)..x, 1 / Real.log t) :=
  (artin_all_valid_bases a hnsq hne).2.2

/-- Qualitative Artin Primitive Root Conjecture: every valid integer base `a : ℤ`
(`¬ IsSquare a ∧ a ≠ -1`) is a primitive root modulo infinitely many primes. -/
theorem artin_infinite_of_valid (a : ℤ) (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    (S a).Infinite := by
  have h := artin_all_valid_bases a hnsq hne
  exact infinite_of_hasDensity_pos h.1 h.2.1

/-- Complete qualitative classification for all integers `a : ℤ`. -/
theorem artin_infinite_iff (a : ℤ) :
    (S a).Infinite ↔ ¬ IsSquare a ∧ a ≠ -1 := by
  constructor
  · intro hinf
    by_contra h
    have hc : IsSquare a ∨ a = -1 := by tauto
    exact hinf ((Set.toFinite {2, 3}).subset (S_subset_of_isSquare_or_eq_neg_one hc))
  · rintro ⟨h1, h2⟩
    exact artin_infinite_of_valid a h1 h2

/-- Explicit unbounded primitive-root statement using `IsPrimitiveRoot (a : ZMod p) (p - 1)`. -/
theorem artin_exists_ge_primitive_root (a : ℤ) (hnsq : ¬ IsSquare a) (hne : a ≠ -1) (B : ℕ) :
    ∃ p ≥ B, p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1) := by
  have hinf := artin_infinite_of_valid a hnsq hne
  obtain ⟨p, hpS, hpB⟩ := Set.infinite_iff_exists_gt.mp hinf B
  exact ⟨p, hpB.le, (mem_S_iff_isPrimitiveRoot a p).mp hpS⟩

end ArtinAllBases

#check ArtinAllBases.artin_all_valid_bases
#check ArtinAllBases.artin_all_integers
#check ArtinAllBases.artin_all_valid_bases_explicit
#check ArtinAllBases.artin_infinite_of_valid
#check ArtinAllBases.artin_infinite_iff
#print axioms ArtinAllBases.artin_all_valid_bases
#print axioms ArtinAllBases.artin_all_integers
#print axioms ArtinAllBases.artin_all_valid_bases_explicit
#print axioms ArtinAllBases.artin_infinite_of_valid
#print axioms ArtinAllBases.artin_infinite_iff
#print axioms ArtinAllBases.artin_exists_ge_primitive_root
#print axioms ArtinAllBases.artin_generic
#print axioms ArtinAllBases.artin_non_power_modeq_one
#print axioms ArtinAllBases.artin_odd_power_not_modeq_one
#print axioms ArtinAllBases.artin_odd_power_modeq_one
#print axioms ArtinAllBases.artin_nat_odd_power_modeq_one
