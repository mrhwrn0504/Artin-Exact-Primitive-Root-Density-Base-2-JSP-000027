import ArtinTwo.Finite
import ArtinTwo.Reduction
import ArtinAllBases.KummerGeneral

/-!
# Finite-Level Sieve and Euler-Product Limit for Arbitrary Valid Bases

Generalizes `ArtinTwo.Finite` to EVERY valid integer base `a : ℤ` (`¬ IsSquare a ∧ a ≠ -1`),
covering simultaneously:
- generic non-powers with `a₀ ≢ 1 [ZMOD 4]`
- non-powers with `a₀ ≡ 1 [ZMOD 4]` (previously unformalized even conditionally)
- odd powers `a = b ^ m` (`m > 1` odd, `b : ℤ` possibly negative) with `b₀ ≢ 1 [ZMOD 4]`
- odd powers `a = b ^ m` (`m > 1` odd, `b : ℤ` possibly negative) with `b₀ ≡ 1 [ZMOD 4]`.
-/

noncomputable section

open scoped Classical BigOperators Topology

namespace ArtinAllBases.FiniteGeneral

open Set Filter Polynomial Elliott Artin.FiniteLevel ArtinAllBases.KummerGeneral
open ArtinPrimitiveRootsConjecture

private theorem relative_of_scaled (engine : polynomialSplittingDensity) {S : ℕ → Prop} {c : ℝ}
    (h : Tendsto (fun x : ℝ => primeCount S x * (Real.log x / x)) atTop (𝓝 c)) :
    {p : ℕ | p.Prime ∧ S p}.HasDensity c {p | p.Prime} := by
  have : IsSplittingField ℚ ℚ (X : ℚ[X]) := ⟨by simp, Subsingleton.elim _ _⟩
  have hdegree : splittingDegree (X : ℚ[X]) = 1 := by
    rw [splittingDegree, ← (IsSplittingField.algEquiv ℚ (X : ℚ[X])).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have hall : Tendsto (fun x : ℝ => primeCount (fun _ => True) x * (Real.log x / x)) atTop (𝓝 1) := by
    simpa only [Polynomial.map_X, Splits.X, hdegree, Nat.cast_one, div_one] using engine X monic_X
  have ht := ((h.div hall one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hne : Real.log (n : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero (Real.log_pos hn').ne' (by positivity)
  change primeCount S n * _ / (primeCount (fun _ => True) n * _) = _
  rw [mul_div_mul_right _ _ hne]
  have hnum : (({p : ℕ | p.Prime ∧ S p} ∩ {p | p.Prime}) ∩ Set.Iio n) =
      (((Nat.primesBelow n).filter S : Finset ℕ) : Set ℕ) := by
    ext p
    simp [Nat.mem_primesBelow, Set.mem_Iio]; tauto
  have hden : ({p : ℕ | p.Prime} ∩ Set.Iio n) = (Nat.primesBelow n : Set ℕ) := by
    ext p
    simp [Nat.mem_primesBelow, and_comm]
  rw [Set.partialDensity, hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset]
  simp [primeCount]

/-- Finite-level joint splitting density for arbitrary nonzero `a : ℤ` in terms of `kummerDegree`. -/
theorem joint_kummerDegree (engine : polynomialSplittingDensity) (a : ℤ) (ha0 : a ≠ 0)
    (Q : Finset Nat.Primes) :
    {p : ℕ | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧ ∀ q ∈ Q,
      q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1}.HasDensity
      (1 / (Artin.kummerDegree a (level Q) : ℝ)) {p | p.Prime} := by
  let k := level Q
  have hk : k ≠ 0 := (squarefree_level Q).ne_zero
  let f : ℤ[X] := X ^ k - C a
  have hlim := engine f (monic_X_pow_sub_C _ hk)
  have hmap : f.map (Int.castRingHom ℚ) = X ^ k - C (a : ℚ) := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
  rw [hmap] at hlim
  simp only [and_assoc]
  apply relative_of_scaled engine
  apply density_congr (B := max k a.natAbs) _ hlim
  intro p hp hb
  have hklt : k < p := lt_of_le_of_lt (le_max_left ..) hb
  have halt : a.natAbs < p := lt_of_le_of_lt (le_max_right ..) hb
  have hkp : ¬ p ∣ k := fun h => hklt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h)
  have hap : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    exact halt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0)
      (by simpa using Int.natAbs_dvd_natAbs.mpr h))
  simpa [f, k, hap, Polynomial.map_sub, Polynomial.map_pow] using (split_iff Q hp hap hkp).symm

theorem relativeDensityDiff {S T R : Set ℕ} {s t : ℝ}
    (hTS : T ⊆ S) (hS : S.HasDensity s R) (hT : T.HasDensity t R) :
    (S \ T).HasDensity (s - t) R := by
  unfold Set.HasDensity at *
  refine (hS.sub hT).congr' (Eventually.of_forall fun b => ?_)
  dsimp [Set.partialDensity]
  have hcut : ((S \ T) ∩ R) ∩ Set.Iio b =
      ((S ∩ R) ∩ Set.Iio b) \ ((T ∩ R) ∩ Set.Iio b) := by
    ext n
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : (T ∩ R) ∩ Set.Iio b ⊆ (S ∩ R) ∩ Set.Iio b :=
    fun _ hn => ⟨⟨hTS hn.1.1, hn.1.2⟩, hn.2⟩
  have hfinite : ((S ∩ R) ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hfinite
  have hreal : ((((S ∩ R) ∩ Set.Iio b) \ ((T ∩ R) ∩ Set.Iio b)).ncard : ℝ) +
      ((((T ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) =
      ((((S ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [hcut, ← sub_div]
  congr 1
  exact (eq_sub_of_add_eq hreal).symm

theorem markedSieve (R : Set ℕ) (E : Nat.Primes → ℕ → Prop)
    (w u : Nat.Primes → ℝ) (P : Finset Nat.Primes) :
    ∀ (A : Set ℕ) (c d : ℝ),
      (∀ Q ⊆ P, {n ∈ A | ∀ q ∈ Q, E q n}.HasDensity
        (c * ∏ q ∈ Q, w q + d * ∏ q ∈ P, (if q ∈ Q then w q else u q)) R) →
      {n ∈ A | ∀ q ∈ P, ¬ E q n}.HasDensity
        (c * ∏ q ∈ P, (1 - w q) + d * ∏ q ∈ P, (u q - w q)) R := by
  induction P using Finset.induction_on with
  | empty => intro A c d h; simpa using h ∅ (Finset.empty_subset _)
  | @insert q P hq ih =>
    intro A c d h
    have hA := ih A c (d * u q) (by
      intro Q hQP
      have hqQ : q ∉ Q := fun hx => hq (hQP hx)
      simpa only [Finset.prod_insert hq, hqQ, ↓reduceIte, mul_assoc] using
        h Q (hQP.trans (Finset.subset_insert q P)))
    let B : Set ℕ := {n ∈ A | E q n}
    have hB := ih B (c * w q) (d * w q) (by
      intro Q hQP
      have hqQ : q ∉ Q := fun hx => hq (hQP hx)
      have hEq : {n ∈ A | ∀ r ∈ insert q Q, E r n} =
          {n ∈ B | ∀ r ∈ Q, E r n} := by
        ext n; simp only [B, Set.mem_ofPred_eq, Finset.forall_mem_insert]; tauto
      have hj := h (insert q Q) (Finset.insert_subset_insert q hQP)
      rw [hEq, Finset.prod_insert hqQ, Finset.prod_insert hq] at hj
      simp only [Finset.mem_insert_self, ↓reduceIte] at hj
      have he : (∏ r ∈ P, (if r ∈ insert q Q then w r else u r)) =
          ∏ r ∈ P, (if r ∈ Q then w r else u r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hn : r ≠ q := fun he => hq (he ▸ hr)
        simp [hn]
      simpa only [he, mul_assoc] using hj)
    have hsub : {n ∈ B | ∀ r ∈ P, ¬ E r n} ⊆ {n ∈ A | ∀ r ∈ P, ¬ E r n} :=
      fun _ hn => ⟨hn.1.1, hn.2⟩
    have hd := relativeDensityDiff hsub hA hB
    have hEq : {n ∈ A | ∀ r ∈ P, ¬ E r n} \ {n ∈ B | ∀ r ∈ P, ¬ E r n} =
        {n ∈ A | ∀ r ∈ insert q P, ¬ E r n} := by
      ext n; simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert]; tauto
    rw [hEq] at hd
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    convert hd using 1
    ring

def sieveWeight (m : ℕ) (q : Nat.Primes) : ℝ :=
  if q.val ∣ m then 1 / (q.val - 1 : ℝ) else 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))

private def primeVal (q : Nat.Primes) : ℕ := q.val

private lemma factors_level (Q : Finset Nat.Primes) :
    (level Q).primeFactors = Q.image primeVal := by
  have he : level Q = ∏ p ∈ Q.image primeVal, p := by
    rw [Finset.prod_image (g := primeVal) (fun _ _ _ _ h => Subtype.ext h)]; rfl
  rw [he, Nat.primeFactors_prod]
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.property

private lemma marked_iff {D : ℕ} (hD : Squarefree D) (Q : Finset Nat.Primes) :
    (∀ q : Nat.Primes, q.val ∣ 2 * D → q ∈ Q) ↔ D ∣ level Q ∧ twoPrime ∈ Q := by
  have mem (q : Nat.Primes) : q.val ∣ level Q ↔ q ∈ Q := by
    have hx : q.val ∈ (level Q).primeFactors ↔ q.val ∣ level Q := by
      simp [Nat.mem_primeFactors, q.property, (squarefree_level Q).ne_zero]
    rw [← hx, factors_level]
    constructor
    · intro h
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
      exact (show r = q from Subtype.ext he) ▸ hr
    · exact fun h => Finset.mem_image.mpr ⟨q, h, rfl⟩
  constructor
  · intro h
    refine ⟨?_, h twoPrime (dvd_mul_right ..)⟩
    rw [← Nat.prod_primeFactors_of_squarefree hD]
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hr)).2 hne)
    · intro p hp
      let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
      exact (mem q).2 (h q (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _))
  · rintro ⟨hd, h2⟩ q hq
    rcases q.property.dvd_mul.mp hq with h | h
    · exact (show q = twoPrime from
        Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).1 h)) ▸ h2
    · exact (mem q).1 (h.trans hd)

private lemma markedMoment {D m : ℕ} (hD : Squarefree D) {P Q : Finset Nat.Primes}
    (hQ : Q ⊆ P) (hP : ∀ q : Nat.Primes, q.val ∣ 2 * D → q ∈ P) :
    (∏ q ∈ P, (if q ∈ Q then sieveWeight m q else if q.val ∣ 2 * D then 0 else 1)) =
      if D ∣ level Q ∧ twoPrime ∈ Q then ∏ q ∈ Q, sieveWeight m q else 0 := by
  by_cases H : ∀ q : Nat.Primes, q.val ∣ 2 * D → q ∈ Q
  · have hH := (marked_iff hD Q).mp H
    simp only [hH]
    calc _ = ∏ q ∈ P, (if q ∈ Q then sieveWeight m q else 1) := by
              refine Finset.prod_congr rfl fun q _ => ?_
              by_cases h : q ∈ Q
              · simp [h]
              · have hn : ¬ q.val ∣ 2 * D := fun hd => h (H q hd)
                simp [h, hn]
         _ = _ := by
           rw [← Finset.prod_filter]
           congr 1
           ext r
           exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hQ h, h⟩⟩
  · have hH : ¬ (D ∣ level Q ∧ twoPrime ∈ Q) := fun hc => H ((marked_iff hD Q).mpr hc)
    simp only [hH, ↓reduceIte]
    push Not at H
    obtain ⟨q, hd, hq⟩ := H
    exact Finset.prod_eq_zero (hP q hd) (by simp [hq, hd])

private def ratio (m p : ℕ) : ℝ :=
  if p ∣ m then 1 / (2 - p : ℝ) else 1 / (1 + p - p ^ 2 : ℝ)

private lemma correction_general {b₀ : ℤ} {m : ℕ} (hm : Odd m) (hsq : Squarefree b₀)
    (h4 : b₀ ≡ 1 [ZMOD 4]) (P : Finset Nat.Primes)
    (hP : ∀ q : Nat.Primes, q.val ∣ 2 * b₀.natAbs → q ∈ P) :
    (∏ q ∈ P, (1 - sieveWeight m q)) +
        (∏ q ∈ P, ((if q.val ∣ 2 * b₀.natAbs then 0 else 1) - sieveWeight m q)) =
      (∏ q ∈ P, (1 - sieveWeight m q)) * entanglementFactor b₀ m := by
  let D := b₀.natAbs
  have hoddMod : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  have hd : ¬ 2 ∣ D := by
    intro h2
    have h2z : (2 : ℤ) ∣ b₀ := Int.natCast_dvd.mpr h2
    change b₀ % 4 = 1 % 4 at h4
    omega
  have htwo : twoPrime ∈ P := hP twoPrime (dvd_mul_right ..)
  have pt (q : Nat.Primes) :
      ((if q.val ∣ 2 * D then 0 else 1) - sieveWeight m q) =
      (1 - sieveWeight m q) * (if q = twoPrime then (-1 : ℝ) else 1) *
        (if q.val ∣ D then ratio m q.val else 1) := by
    by_cases h2 : q = twoPrime
    · subst q
      norm_num [sieveWeight, hoddMod, hd]
    · have hn : q.val ≠ 2 := fun h => h2 (Subtype.ext h)
      have hn2 := (Nat.prime_dvd_prime_iff_eq q.property Nat.prime_two).not.mpr hn
      have hgt : (2 : ℝ) < q.val := by exact_mod_cast (show 2 < q.val by have := q.property.two_le; omega)
      by_cases h : q.val ∣ D
      · simp only [q.property.dvd_mul, hn2, false_or, h, h2, ite_false, ite_true, zero_sub, mul_one]
        unfold sieveWeight ratio
        have h0 : (q.val : ℝ) ≠ 0 := by linarith
        have h1 : (q.val : ℝ) - 1 ≠ 0 := by linarith
        have h2' : 2 - (q.val : ℝ) ≠ 0 := by linarith
        have h3 : 1 + (q.val : ℝ) - (q.val : ℝ) ^ 2 ≠ 0 := by nlinarith [sq_nonneg ((q.val : ℝ) - 2)]
        split_ifs <;> field_simp [h0, h1, h2', h3] <;> ring
      · simp [q.property.dvd_mul, hn2, h, h2]
  change _ + (∏ q ∈ P, ((if q.val ∣ 2 * D then 0 else 1) - sieveWeight m q)) = _
  rw [Finset.prod_congr rfl (fun q _ => pt q), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq']
  simp only [htwo, ↓reduceIte]
  have hDne : D ≠ 0 := Int.natAbs_ne_zero.mpr hsq.ne_zero
  have hf : (P.filter (fun q => q.val ∣ D)).image primeVal = D.primeFactors := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Nat.mem_primeFactors.mpr ⟨q.property, (Finset.mem_filter.mp hq).2, hDne⟩
    · intro hp
      obtain ⟨hp', hd', _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_image.mpr ⟨⟨p, hp'⟩, Finset.mem_filter.mpr ⟨hP _ (dvd_mul_of_dvd_right hd' _), hd'⟩, rfl⟩
  have hr : (∏ q ∈ P, if q.val ∣ D then ratio m q.val else 1) =
      ∏ p ∈ D.primeFactors, ratio m p := by
    rw [← Finset.prod_filter, ← hf, Finset.prod_image (g := primeVal) (fun _ _ _ _ h => Subtype.ext h)]
    rfl
  rw [hr]
  have hm0 : m ≠ 0 := fun hz => hoddMod (hz ▸ dvd_zero 2)
  have fi : D.primeFactors.filter (· ∣ m) = (D.gcd m).primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    have hG : D.gcd m ≠ 0 := Nat.gcd_ne_zero_right hm0
    tauto
  have fn : D.primeFactors.filter (fun p => ¬ p ∣ m) = D.primeFactors \ m.primeFactors := by
    ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primeFactors]; tauto
  unfold ratio
  rw [Finset.prod_ite, fi, fn, entanglementFactor_of_modEq h4]
  dsimp only [D]
  ring

/-- Eventually in `P : Finset Nat.Primes`, the `P`-sifted prime set has exact density
`(∏ q ∈ P, (1 - sieveWeight m q)) * entanglementFactor b₀ m`. -/
theorem finite_level_density_general {a b b₀ s : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare a) (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hbs : b = b₀ * s ^ 2) (hsq : Squarefree b₀) :
    ∀ᶠ P : Finset Nat.Primes in atTop,
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}.HasDensity
        ((∏ q ∈ P, (1 - sieveWeight m q)) * entanglementFactor b₀ m) {p | p.Prime} := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hnsq ⟨0, by simp⟩
  have hjoint (Q : Finset Nat.Primes) :=
    joint_kummerDegree polynomialSplittingDensity_proved a ha0 Q
  by_cases h4 : b₀ ≡ 1 [ZMOD 4]
  · have hDne : 2 * b₀.natAbs ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr hsq.ne_zero)
    let P₀ : Finset Nat.Primes := (2 * b₀.natAbs).primeFactors.subtype Nat.Prime
    filter_upwards [eventually_ge_atTop P₀] with P hP
    have hP' : ∀ q : Nat.Primes, q.val ∣ 2 * b₀.natAbs → q ∈ P := by
      intro q hq
      apply hP
      exact Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨q.property, hq, hDne⟩)
    have hsq_abs : Squarefree b₀.natAbs := Int.squarefree_natAbs.mpr hsq
    have hs := markedSieve {p | Nat.Prime p}
      (fun q p => q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
      (sieveWeight m) (fun q => if q.val ∣ 2 * b₀.natAbs then 0 else 1) P
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0} 1 1 (by
        intro Q hQ
        have h := hjoint Q
        rw [degree_weight_general hnsq ha hm1 hmodd hnp hbs hsq Q] at h
        rw [markedMoment hsq_abs hQ hP']
        simp only [h4, true_and] at h
        by_cases hc : b₀.natAbs ∣ level Q ∧ twoPrime ∈ Q
        · simpa [hc, two_mul, sieveWeight] using h
        · simpa [hc, sieveWeight] using h)
    simp only [one_mul, correction_general hmodd hsq h4 P hP'] at hs
    simpa only [Set.mem_ofPred_eq, not_and, and_assoc] using hs
  · refine Eventually.of_forall fun P => ?_
    rw [entanglementFactor_of_not_modEq h4, mul_one]
    have hs := markedSieve {p | Nat.Prime p}
      (fun q p => q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
      (sieveWeight m) (fun _ => 1) P
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0} 1 0 (by
        intro Q _
        have h := hjoint Q
        rw [degree_weight_general hnsq ha hm1 hmodd hnp hbs hsq Q,
          show (if b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ level Q ∧ twoPrime ∈ Q then (2 : ℝ) else 1) = 1 from
            by simp [h4],
          one_mul] at h
        simpa [sieveWeight] using h)
    simpa only [Set.mem_ofPred_eq, not_and, and_assoc, one_mul, zero_mul, add_zero] using hs

/-- The finite-level density approximations converge to
`ArtinConstant * powCorrectionFactor m * entanglementFactor b₀ m`. -/
theorem tendsto_finite_density_general {m : ℕ} (hm : Odd m) (b₀ : ℤ) :
    Tendsto
      (fun P : Finset Nat.Primes => (∏ q ∈ P, (1 - sieveWeight m q)) * entanglementFactor b₀ m)
      atTop (𝓝 (ArtinConstant * powCorrectionFactor m * entanglementFactor b₀ m)) := by
  have hm0 : m ≠ 0 := by obtain ⟨t, rfl⟩ := hm; omega
  have hoddMod : ¬ 2 ∣ m := fun hd => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  let Pm : Finset Nat.Primes := m.primeFactors.subtype Nat.Prime
  have hfactor (q : Nat.Primes) :
      1 - sieveWeight m q =
        (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))) *
          (if q.val ∣ m then (q.val : ℝ) * (q.val - 2 : ℝ) / ((q.val : ℝ) ^ 2 - q.val - 1)
           else 1) := by
    by_cases hqm : q.val ∣ m
    · have hq2 : q.val ≠ 2 := fun h => hoddMod (h ▸ hqm)
      have hq3 : (3 : ℝ) ≤ q.val := by
        exact_mod_cast (show 3 ≤ q.val by have := q.property.two_le; omega)
      have h1 : (q.val : ℝ) ≠ 0 := by linarith
      have h2 : (q.val : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (q.val : ℝ) ^ 2 - q.val - 1 ≠ 0 := by nlinarith
      have hl : 1 - 1 / ((q.val : ℝ) - 1) = ((q.val : ℝ) - 2) / ((q.val : ℝ) - 1) := by
        rw [one_sub_div h2]; ring
      have hr1 : 1 - 1 / ((q.val : ℝ) * ((q.val : ℝ) - 1)) =
          ((q.val : ℝ) ^ 2 - (q.val : ℝ) - 1) / ((q.val : ℝ) * ((q.val : ℝ) - 1)) := by
        rw [one_sub_div (mul_ne_zero h1 h2)]; ring
      simp only [sieveWeight, hqm, ↓reduceIte]
      rw [hl, hr1, div_mul_div_comm, div_eq_div_iff h2 (mul_ne_zero (mul_ne_zero h1 h2) h3)]
      ring
    · simp [sieveWeight, hqm]
  have hPm_eq :
      ∀ᶠ P : Finset Nat.Primes in atTop,
        (∏ q ∈ P, (1 - sieveWeight m q)) =
          (∏ q ∈ P, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) * powCorrectionFactor m := by
    filter_upwards [eventually_ge_atTop Pm] with P hP
    rw [Finset.prod_congr rfl (fun q _ => hfactor q), Finset.prod_mul_distrib]
    congr 1
    have hfilt : (P.filter (fun q : Nat.Primes => q.val ∣ m)).image primeVal = m.primeFactors := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact Nat.mem_primeFactors.mpr ⟨q.property, (Finset.mem_filter.mp hq).2, hm0⟩
      · intro hp
        obtain ⟨hp', hd', _⟩ := Nat.mem_primeFactors.mp hp
        refine Finset.mem_image.mpr ⟨⟨p, hp'⟩, Finset.mem_filter.mpr ⟨hP ?_, hd'⟩, rfl⟩
        exact Finset.mem_subtype.mpr hp
    calc (∏ q ∈ P, if q.val ∣ m then
            (q.val : ℝ) * (q.val - 2 : ℝ) / ((q.val : ℝ) ^ 2 - q.val - 1) else 1)
        = ∏ q ∈ P.filter (fun q : Nat.Primes => q.val ∣ m),
            ((q.val : ℝ) * (q.val - 2 : ℝ) / ((q.val : ℝ) ^ 2 - q.val - 1)) := by
          rw [← Finset.prod_filter]
      _ = ∏ p ∈ (P.filter (fun q : Nat.Primes => q.val ∣ m)).image primeVal,
            ((p : ℝ) * (p - 2 : ℝ) / ((p : ℝ) ^ 2 - p - 1)) := by
          rw [Finset.prod_image (g := primeVal) (fun _ _ _ _ h => Subtype.ext h)]
          rfl
      _ = powCorrectionFactor m := by
          rw [hfilt]
          rfl
  have hArtin :
      Tendsto (fun P : Finset Nat.Primes => ∏ q ∈ P, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))))
        atTop (𝓝 ArtinConstant) := by
    have hp := OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.artin_prod_limit
    unfold HasProd at hp
    simpa [ArtinConstant] using hp
  have hmain :
      Tendsto (fun P : Finset Nat.Primes => ∏ q ∈ P, (1 - sieveWeight m q))
        atTop (𝓝 (ArtinConstant * powCorrectionFactor m)) :=
    (hArtin.mul_const (powCorrectionFactor m)).congr' (hPm_eq.mono fun _ h => h.symm)
  exact hmain.mul_const (entanglementFactor b₀ m)

/-- Generalized `relative_sieve` requiring density on `F i` only eventually along `L`. -/
theorem relative_sieve_eventually {ι : Type*} (R S : Set ℕ) (F T : ι → Set ℕ)
    (L : Filter ι) [L.NeBot] (d : ι → ℝ) (D : ℝ)
    (sub : ∀ i, S ⊆ F i) (miss : ∀ i, F i ⊆ S ∪ T i)
    (approx : ∀ᶠ i in L, (F i).HasDensity (d i) R) (lim : Tendsto d L (𝓝 D))
    (tail : ∀ ε > (0 : ℝ), ∀ᶠ i in L, ∀ᶠ N : ℕ in atTop, (T i).partialDensity R N < ε) :
    S.HasDensity D R := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨i, ⟨hi, ht⟩, happ⟩ := (((Metric.tendsto_nhds.mp lim _ pos).and (tail _ pos)).and approx).exists
  have near := Metric.tendsto_nhds.mp happ _ pos
  filter_upwards [near, ht] with N hn htail
  have low :=
    (OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.pd_mono
      (R := R) (miss i) N).trans
    (OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.pd_union
      S (T i) R N)
  have high :=
    OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.pd_mono
      (R := R) (sub i) N
  rw [Real.dist_eq, abs_lt] at hi hn ⊢
  change -(ε / 3) < (F i).partialDensity R N - d i ∧ (F i).partialDensity R N - d i < ε / 3 at hn
  change -ε < S.partialDensity R N - D ∧ S.partialDensity R N - D < ε
  constructor <;> linarith

end ArtinAllBases.FiniteGeneral
