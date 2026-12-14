import ArtinAllBases

/-!
# Concrete Sanity Checks Across All Base Regimes

Verifies exact primitive-root densities (as rational multiples of `ArtinConstant`),
infinitude / finiteness, and `artinDensity` values for representative positive, negative,
generic, entangled (`a₀ ≡ 1 [ZMOD 4]`), odd-power, and degenerate integer bases:
- Generic: `2`, `3`, `-2`, `-4` (`ArtinConstant`)
- Non-power `a₀ ≡ 1 [ZMOD 4]`: `5` (`20/19 * C`), `-3` (`6/5 * C`), `-7` (`42/41 * C`)
- Odd power `b₀ ≢ 1 [ZMOD 4]`: `8` (`3/5 * C`), `-8` (`3/5 * C`)
- Odd power `b₀ ≡ 1 [ZMOD 4]`: `125` (`12/19 * C`), `-27` (`6/5 * C`)
- Degenerate: `-1`, `0`, `1`, `4`, `9` (`0`, finite `S a`).
-/

namespace ArtinAllBases.Examples

open ArtinPrimitiveRootsConjecture

private lemma squarefree_of_natAbs_prime {b₀ : ℤ} (hp : b₀.natAbs.Prime) : Squarefree b₀ := by
  rw [← Int.squarefree_natAbs]
  exact hp.squarefree

private lemma nonpow_of_neg_le_seven {b : ℤ} (hbneg : b < 0) (hb1 : 1 < b.natAbs)
    (hb7 : b.natAbs ≤ 7) : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u := by
  intro v u hu h
  by_cases hu2 : u = 2
  · subst hu2
    rw [sq] at h
    have hv : 0 ≤ v * v := mul_self_nonneg v
    linarith
  · have hu3 : 3 ≤ u := by omega
    have hnat : b.natAbs = v.natAbs ^ u := by
      have := congrArg Int.natAbs h
      simpa [Int.natAbs_pow] using this
    by_cases hv1 : v.natAbs ≤ 1
    · have hle : v.natAbs ^ u ≤ 1 ^ u := Nat.pow_le_pow_left hv1 u
      rw [one_pow] at hle
      omega
    · have hv2 : 2 ≤ v.natAbs := by omega
      have h8 : 8 ≤ v.natAbs ^ u := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu3
          _ ≤ v.natAbs ^ u := Nat.pow_le_pow_left hv2 u
      omega

private lemma not_isSquare_pos_le_seven {b : ℤ} (h4 : b ≠ 4) (_hbpos : 0 < b)
    (hb1 : 1 < b.natAbs) (hb7 : b.natAbs ≤ 7) : ¬ IsSquare b := by
  rintro ⟨r, rfl⟩
  have hnat : r.natAbs * r.natAbs = (r * r).natAbs := (Int.natAbs_mul r r).symm
  match hn : r.natAbs with
  | 0 | 1 => simp [hn] at hnat; omega
  | 2 =>
    have hrr : r * r = 4 := by
      have habs : (r * r).natAbs = 4 := by rw [← hnat, hn]
      have hnn : 0 ≤ r * r := mul_self_nonneg r
      omega
    exact h4 hrr
  | n + 3 =>
    have h9 : 9 ≤ (r * r).natAbs := by
      rw [← hnat, hn]
      nlinarith
    omega

private lemma nonpow_of_pos_le_seven {b : ℤ} (h4 : b ≠ 4) (hbpos : 0 < b)
    (hb1 : 1 < b.natAbs) (hb7 : b.natAbs ≤ 7) : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u := by
  have hnsq := not_isSquare_pos_le_seven h4 hbpos hb1 hb7
  intro v u hu h
  by_cases hu2 : u = 2
  · subst hu2
    exact hnsq ⟨v, by rw [h, sq]⟩
  · have hu3 : 3 ≤ u := by omega
    have hnat : b.natAbs = v.natAbs ^ u := by
      have := congrArg Int.natAbs h
      simpa [Int.natAbs_pow] using this
    by_cases hv1 : v.natAbs ≤ 1
    · have hle : v.natAbs ^ u ≤ 1 ^ u := Nat.pow_le_pow_left hv1 u
      rw [one_pow] at hle
      omega
    · have hv2 : 2 ≤ v.natAbs := by omega
      have h8 : 8 ≤ v.natAbs ^ u := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu3
          _ ≤ v.natAbs ^ u := Nat.pow_le_pow_left hv2 u
      omega

private lemma powCorrectionFactor_three : powCorrectionFactor 3 = 3 / 5 := by
  have h3 := primeFactors_eq_singleton_of_prime 3 Nat.prime_three
  unfold powCorrectionFactor
  rw [h3, Finset.prod_singleton]
  norm_num

private lemma entanglementFactor_five_one : entanglementFactor 5 1 = 20 / 19 := by
  have h5 := primeFactors_eq_singleton_of_prime 5 (by decide)
  have hmod : (5 : ℤ) ≡ 1 [ZMOD 4] := by change (5 : ℤ) % 4 = 1 % 4; omega
  rw [entanglementFactor_of_modEq hmod]
  simp [show (5 : ℤ).natAbs = 5 from rfl, h5]
  norm_num

private lemma entanglementFactor_neg_three_one : entanglementFactor (-3) 1 = 6 / 5 := by
  have h3 := primeFactors_eq_singleton_of_prime 3 Nat.prime_three
  have hmod : (-3 : ℤ) ≡ 1 [ZMOD 4] := by change (-3 : ℤ) % 4 = 1 % 4; omega
  rw [entanglementFactor_of_modEq hmod]
  simp [show (-3 : ℤ).natAbs = 3 from rfl, h3]
  norm_num

private lemma entanglementFactor_neg_seven_one : entanglementFactor (-7) 1 = 42 / 41 := by
  have h7 := primeFactors_eq_singleton_of_prime 7 (by decide)
  have hmod : (-7 : ℤ) ≡ 1 [ZMOD 4] := by change (-7 : ℤ) % 4 = 1 % 4; omega
  rw [entanglementFactor_of_modEq hmod]
  simp [show (-7 : ℤ).natAbs = 7 from rfl, h7]
  norm_num

private lemma entanglementFactor_five_three : entanglementFactor 5 3 = 20 / 19 := by
  have h5 := primeFactors_eq_singleton_of_prime 5 (by decide)
  have h3 := primeFactors_eq_singleton_of_prime 3 Nat.prime_three
  have hmod : (5 : ℤ) ≡ 1 [ZMOD 4] := by change (5 : ℤ) % 4 = 1 % 4; omega
  have hs : ({5} : Finset ℕ) \ {3} = {5} := by decide
  rw [entanglementFactor_of_modEq hmod]
  simp [show (5 : ℤ).natAbs = 5 from rfl, show (5 : ℕ).gcd 3 = 1 from rfl, h5, h3, hs]
  norm_num

private lemma entanglementFactor_neg_three_three : entanglementFactor (-3) 3 = 2 := by
  have h3 := primeFactors_eq_singleton_of_prime 3 Nat.prime_three
  have hmod : (-3 : ℤ) ≡ 1 [ZMOD 4] := by change (-3 : ℤ) % 4 = 1 % 4; omega
  rw [entanglementFactor_of_modEq hmod]
  simp [show (-3 : ℤ).natAbs = 3 from rfl, h3]
  norm_num

private lemma nonpow_of_sq_mul {b : ℤ} (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u) :
    ∀ (n : ℤ) (m : ℕ), m ≠ 1 → b ≠ n ^ m := by
  intro n m hm h
  by_cases hm0 : m = 0
  · subst hm0
    exact hnp 1 2 (by decide) (by simpa using h)
  · exact hnp n m (by omega) h

private lemma valid_summary {d : ℝ} (a0 : ℤ)
    (hnsq : ¬ IsSquare a0) (hne : a0 ≠ -1)
    (hdens : (S a0).HasDensity d {p | p.Prime}) :
    artinDensity a0 = d ∧ (S a0).HasDensity d {p | p.Prime} ∧ (S a0).Infinite :=
  ⟨hasDensity_unique (artin_all_valid_bases a0 hnsq hne).2.1 hdens,
   hdens, artin_infinite_of_valid a0 hnsq hne⟩

/-! ### Generic bases (`ArtinConstant`) -/

theorem density_base_2 :
    artinDensity 2 = ArtinConstant ∧ (S 2).HasDensity ArtinConstant {p | p.Prime} ∧ (S 2).Infinite :=
  valid_summary 2
    (not_isSquare_pos_le_seven (by decide) (by decide) (by decide) (by decide)) (by decide)
    (artin_generic 2 2 1 (by norm_num)
      (nonpow_of_sq_mul (nonpow_of_pos_le_seven (by decide) (by decide) (by decide) (by decide)))
      (squarefree_of_natAbs_prime (by decide)) (by change (2 : ℤ) % 4 ≠ 1 % 4; omega))

theorem density_base_3 :
    artinDensity 3 = ArtinConstant ∧ (S 3).HasDensity ArtinConstant {p | p.Prime} ∧ (S 3).Infinite :=
  valid_summary 3
    (not_isSquare_pos_le_seven (by decide) (by decide) (by decide) (by decide)) (by decide)
    (artin_generic 3 3 1 (by norm_num)
      (nonpow_of_sq_mul (nonpow_of_pos_le_seven (by decide) (by decide) (by decide) (by decide)))
      (squarefree_of_natAbs_prime (by decide)) (by change (3 : ℤ) % 4 ≠ 1 % 4; omega))

theorem density_base_neg_2 :
    artinDensity (-2) = ArtinConstant ∧ (S (-2)).HasDensity ArtinConstant {p | p.Prime} ∧
      (S (-2)).Infinite := by
  have hnsq : ¬ IsSquare (-2 : ℤ) := by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    linarith
  exact valid_summary (-2) hnsq (by decide)
    (artin_generic (-2) (-2) 1 (by norm_num)
      (nonpow_of_sq_mul (nonpow_of_neg_le_seven (by decide) (by decide) (by decide)))
      (squarefree_of_natAbs_prime (by decide)) (by change (-2 : ℤ) % 4 ≠ 1 % 4; omega))

theorem density_base_neg_4 :
    artinDensity (-4) = ArtinConstant ∧ (S (-4)).HasDensity ArtinConstant {p | p.Prime} ∧
      (S (-4)).Infinite := by
  have hnsq : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    linarith
  have hsq1 : Squarefree (-1 : ℤ) := by rw [← Int.squarefree_natAbs]; exact squarefree_one
  exact valid_summary (-4) hnsq (by decide)
    (artin_generic (-4) (-1) 2 (by norm_num)
      (nonpow_of_sq_mul (nonpow_of_neg_le_seven (by decide) (by decide) (by decide)))
      hsq1 (by change (-1 : ℤ) % 4 ≠ 1 % 4; omega))

/-! ### Non-power bases with `a₀ ≡ 1 [ZMOD 4]` -/

theorem density_base_5 :
    artinDensity 5 = ArtinConstant * (20 / 19) ∧
      (S 5).HasDensity (ArtinConstant * (20 / 19)) {p | p.Prime} ∧ (S 5).Infinite := by
  have hdens := artin_non_power_modeq_one 5 5 1 (by norm_num)
    (nonpow_of_sq_mul (nonpow_of_pos_le_seven (by decide) (by decide) (by decide) (by decide)))
    (squarefree_of_natAbs_prime (by decide)) (by change (5 : ℤ) % 4 = 1 % 4; omega)
  rw [entanglementFactor_five_one] at hdens
  exact valid_summary 5
    (not_isSquare_pos_le_seven (by decide) (by decide) (by decide) (by decide)) (by decide) hdens

theorem density_base_neg_3 :
    artinDensity (-3) = ArtinConstant * (6 / 5) ∧
      (S (-3)).HasDensity (ArtinConstant * (6 / 5)) {p | p.Prime} ∧ (S (-3)).Infinite := by
  have hnsq : ¬ IsSquare (-3 : ℤ) := by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    linarith
  have hdens := artin_non_power_modeq_one (-3) (-3) 1 (by norm_num)
    (nonpow_of_sq_mul (nonpow_of_neg_le_seven (by decide) (by decide) (by decide)))
    (squarefree_of_natAbs_prime (by decide)) (by change (-3 : ℤ) % 4 = 1 % 4; omega)
  rw [entanglementFactor_neg_three_one] at hdens
  exact valid_summary (-3) hnsq (by decide) hdens

theorem density_base_neg_7 :
    artinDensity (-7) = ArtinConstant * (42 / 41) ∧
      (S (-7)).HasDensity (ArtinConstant * (42 / 41)) {p | p.Prime} ∧ (S (-7)).Infinite := by
  have hnsq : ¬ IsSquare (-7 : ℤ) := by
    rintro ⟨r, hr⟩
    have : 0 ≤ r * r := mul_self_nonneg r
    linarith
  have hdens := artin_non_power_modeq_one (-7) (-7) 1 (by norm_num)
    (nonpow_of_sq_mul (nonpow_of_neg_le_seven (by decide) (by decide) (by decide)))
    (squarefree_of_natAbs_prime (by decide)) (by change (-7 : ℤ) % 4 = 1 % 4; omega)
  rw [entanglementFactor_neg_seven_one] at hdens
  exact valid_summary (-7) hnsq (by decide) hdens

/-! ### Odd-power bases with `b₀ ≢ 1 [ZMOD 4]` (`8` and `-8`) -/

theorem density_base_8 :
    artinDensity 8 = ArtinConstant * (3 / 5) ∧
      (S 8).HasDensity (ArtinConstant * (3 / 5)) {p | p.Prime} ∧ (S 8).Infinite := by
  have hnp := nonpow_of_pos_le_seven (b := 2) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow (a := 8) (b := 2) (m := 3)
    (by norm_num) (by decide) (Nat.odd_iff.mpr rfl) hnp
  have hdens := artin_odd_power_not_modeq_one 8 2 2 1 3 (by norm_num) (by decide)
    (Nat.odd_iff.mpr rfl) hnp (by norm_num) (squarefree_of_natAbs_prime (by decide))
    (by change (2 : ℤ) % 4 ≠ 1 % 4; omega)
  rw [powCorrectionFactor_three] at hdens
  exact valid_summary 8 hnsq hne hdens

theorem density_base_neg_8 :
    artinDensity (-8) = ArtinConstant * (3 / 5) ∧
      (S (-8)).HasDensity (ArtinConstant * (3 / 5)) {p | p.Prime} ∧ (S (-8)).Infinite := by
  have hnp := nonpow_of_neg_le_seven (b := -2) (by decide) (by decide) (by decide)
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow (a := -8) (b := -2) (m := 3)
    (by norm_num) (by decide) (Nat.odd_iff.mpr rfl) hnp
  have hdens := artin_odd_power_not_modeq_one (-8) (-2) (-2) 1 3 (by norm_num) (by decide)
    (Nat.odd_iff.mpr rfl) hnp (by norm_num) (squarefree_of_natAbs_prime (by decide))
    (by change (-2 : ℤ) % 4 ≠ 1 % 4; omega)
  rw [powCorrectionFactor_three] at hdens
  exact valid_summary (-8) hnsq hne hdens

/-! ### Odd-power bases with `b₀ ≡ 1 [ZMOD 4]` (`125` and `-27`) -/

theorem density_base_125 :
    artinDensity 125 = ArtinConstant * (12 / 19) ∧
      (S 125).HasDensity (ArtinConstant * (12 / 19)) {p | p.Prime} ∧ (S 125).Infinite := by
  have hnp := nonpow_of_pos_le_seven (b := 5) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow (a := 125) (b := 5) (m := 3)
    (by norm_num) (by decide) (Nat.odd_iff.mpr rfl) hnp
  have hdens := artin_odd_power_modeq_one 125 5 5 1 3 (by norm_num) (by decide)
    (Nat.odd_iff.mpr rfl) hnp (by norm_num) (squarefree_of_natAbs_prime (by decide))
    (by change (5 : ℤ) % 4 = 1 % 4; omega)
  rw [powCorrectionFactor_three, entanglementFactor_five_three,
    show ArtinConstant * (3 / 5 : ℝ) * (20 / 19) = ArtinConstant * (12 / 19) by ring] at hdens
  exact valid_summary 125 hnsq hne hdens

theorem density_base_neg_27 :
    artinDensity (-27) = ArtinConstant * (6 / 5) ∧
      (S (-27)).HasDensity (ArtinConstant * (6 / 5)) {p | p.Prime} ∧ (S (-27)).Infinite := by
  have hnp := nonpow_of_neg_le_seven (b := -3) (by decide) (by decide) (by decide)
  obtain ⟨hnsq, hne⟩ := valid_of_odd_pow_nonpow (a := -27) (b := -3) (m := 3)
    (by norm_num) (by decide) (Nat.odd_iff.mpr rfl) hnp
  have hdens := artin_odd_power_modeq_one (-27) (-3) (-3) 1 3 (by norm_num) (by decide)
    (Nat.odd_iff.mpr rfl) hnp (by norm_num) (squarefree_of_natAbs_prime (by decide))
    (by change (-3 : ℤ) % 4 = 1 % 4; omega)
  rw [powCorrectionFactor_three, entanglementFactor_neg_three_three,
    show ArtinConstant * (3 / 5 : ℝ) * 2 = ArtinConstant * (6 / 5) by ring] at hdens
  exact valid_summary (-27) hnsq hne hdens

/-! ### Degenerate bases (`-1`, `0`, `1`, `4`, `9`) -/

private lemma degen_summary (a : ℤ) (h : IsSquare a ∨ a = -1) :
    artinDensity a = 0 ∧ (S a).HasDensity 0 {p | p.Prime} ∧ (S a).Finite :=
  ⟨by simp [artinDensity, h],
   density_zero_of_isSquare_or_neg_one h,
   (Set.toFinite {2, 3}).subset (S_subset_of_isSquare_or_eq_neg_one h)⟩

theorem density_base_neg_1 :
    artinDensity (-1) = 0 ∧ (S (-1)).HasDensity 0 {p | p.Prime} ∧ (S (-1)).Finite :=
  degen_summary (-1) (Or.inr rfl)

theorem density_base_0 :
    artinDensity 0 = 0 ∧ (S 0).HasDensity 0 {p | p.Prime} ∧ (S 0).Finite :=
  degen_summary 0 (Or.inl ⟨0, by norm_num⟩)

theorem density_base_1 :
    artinDensity 1 = 0 ∧ (S 1).HasDensity 0 {p | p.Prime} ∧ (S 1).Finite :=
  degen_summary 1 (Or.inl ⟨1, by norm_num⟩)

theorem density_base_4 :
    artinDensity 4 = 0 ∧ (S 4).HasDensity 0 {p | p.Prime} ∧ (S 4).Finite :=
  degen_summary 4 (Or.inl ⟨2, by norm_num⟩)

theorem density_base_9 :
    artinDensity 9 = 0 ∧ (S 9).HasDensity 0 {p | p.Prime} ∧ (S 9).Finite :=
  degen_summary 9 (Or.inl ⟨3, by norm_num⟩)

end ArtinAllBases.Examples

#print axioms ArtinAllBases.Examples.density_base_2
#print axioms ArtinAllBases.Examples.density_base_neg_3
#print axioms ArtinAllBases.Examples.density_base_neg_8
#print axioms ArtinAllBases.Examples.density_base_125
#print axioms ArtinAllBases.Examples.density_base_neg_27
#print axioms ArtinAllBases.Examples.density_base_neg_1
