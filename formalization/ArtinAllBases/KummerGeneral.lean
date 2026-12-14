import ArtinTwo.Finite
import ArtinAllBases.BaseDecomposition

/-!
# General-Base Kummer Degrees and Cyclotomic-Quadratic Entanglement

Proves for ANY nonzero `a : ℤ` and squarefree `k : ℕ`:
`kummerDegree a k * kummerM a k = k * k.totient`,
and characterizes when `a` is a square in `CyclotomicField k ℚ` for ALL valid bases
`a = b ^ m` (`Odd m`, `b` not a nontrivial power, `b = b₀ * s ^ 2` with `Squarefree b₀`,
including `b₀ < 0` and `b₀ ≡ 1 [ZMOD 4]`).
-/

noncomputable section

open scoped Classical BigOperators

namespace ArtinAllBases.KummerGeneral

open Polynomial IntermediateField Artin Artin.Kummer

/-- `twoPrime` is `2` in `Nat.Primes`. -/
abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

lemma exists_sq_iff {a : ℤ} {k : ℕ} (hk : k ≠ 0) {ζ : KField a k} (hζ : IsPrimitiveRoot ζ k) :
    (∃ β ∈ ℚ⟮ζ⟯, β ^ 2 = (a : KField a k)) ↔ ∃ β : CyclotomicField k ℚ, β ^ 2 = a := by
  have : NeZero k := ⟨hk⟩
  have : IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let _ : Algebra ℚ (CyclotomicField k ℚ) := CyclotomicField.algebra k ℚ
  let e := IsCyclotomicExtension.algEquiv {k} ℚ ℚ⟮ζ⟯ (CyclotomicField k ℚ)
  constructor
  · rintro ⟨β, hβ, h⟩
    refine ⟨e ⟨β, hβ⟩, ?_⟩
    rw [← map_pow, show (⟨β, hβ⟩ : ℚ⟮ζ⟯) ^ 2 = (a : ℚ⟮ζ⟯) from Subtype.ext (by simp [h])]
    simp
  · rintro ⟨γ, h⟩
    refine ⟨(e.symm γ : KField a k), (e.symm γ).2, ?_⟩
    have : (e.symm γ) ^ 2 = (a : ℚ⟮ζ⟯) := by rw [← map_pow, h]; simp
    simpa using congrArg (fun x : ℚ⟮ζ⟯ => (x : KField a k)) this

def kummerM (a : ℤ) (k : ℕ) : ℕ :=
  ∏ q ∈ k.primeFactors.filter (fun q =>
    if q = 2 then ∃ β : CyclotomicField k ℚ, β ^ 2 = a else ∃ c : ℤ, c ^ q = a), q

private lemma pow_gcd_mem {a : ℤ} {k : ℕ} (ha : a ≠ 0) (hk : k ≠ 0)
    {ζ α : KField a k} (hα : α ^ k = a) {i j : ℕ} (hi : α ^ i ∈ ℚ⟮ζ⟯)
    (hj : α ^ j ∈ ℚ⟮ζ⟯) : α ^ Nat.gcd i j ∈ ℚ⟮ζ⟯ := by
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [zero_pow hk] at hα; exact ha (by exact_mod_cast hα.symm)
  have h1 : α ^ (Nat.gcd i j : ℤ) = (α ^ i) ^ (Nat.gcdA i j) * (α ^ j) ^ (Nat.gcdB i j) := by
    rw [Nat.gcd_eq_gcd_ab, zpow_add₀ hα0, zpow_mul, zpow_mul]; simp
  rw [← zpow_natCast, h1]
  exact mul_mem (zpow_mem hi _) (zpow_mem hj _)

private lemma pow_div_mem_iff {a : ℤ} {k : ℕ} (ha : a ≠ 0) (hk : k ≠ 0)
    {ζ α : KField a k} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = a)
    {q : ℕ} (hqk : q ∣ k) (hq0 : q ≠ 0) :
    α ^ (k / q) ∈ ℚ⟮ζ⟯ ↔ ∃ γ ∈ ℚ⟮ζ⟯, γ ^ q = a := by
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← pow_mul, Nat.div_mul_cancel hqk, hα]
  · rintro ⟨γ, hγ, hγq⟩
    have hγ0 : γ ≠ 0 := by
      rintro rfl; rw [zero_pow hq0] at hγq; exact ha (by exact_mod_cast hγq.symm)
    have e1 : (α ^ (k / q)) ^ q = γ ^ q := by rw [← pow_mul, Nat.div_mul_cancel hqk, hα, hγq]
    have hpow : (α ^ (k / q)) ^ k = γ ^ k := by
      obtain ⟨t, ht⟩ := hqk
      calc (α ^ (k / q)) ^ k = ((α ^ (k / q)) ^ q) ^ t := by
            rw [← pow_mul (α ^ (k / q)) q t, ← ht]
        _ = (γ ^ q) ^ t := by rw [e1]
        _ = γ ^ k := by rw [← pow_mul γ q t, ← ht]
    have := div_mem_adjoin_zeta hk hζ hγ0 hpow
    have heq : α ^ (k / q) = (α ^ (k / q) / γ) * γ := by field_simp
    rw [heq]; exact mul_mem this hγ

theorem kummerDegree_mul_kummerM {a : ℤ} {k : ℕ} (ha : a ≠ 0) (hk : Squarefree k) :
    kummerDegree a k * kummerM a k = k * k.totient := by
  have hk0 : k ≠ 0 := hk.ne_zero
  obtain ⟨ζ, α, d, hζ, hα, ⟨m, hm⟩, hd0, hdeg, hmem, hmin⟩ := exists_structure ha hk0
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hk0 hm
  have hmsq : Squarefree m := hk.squarefree_of_dvd ⟨d, by rw [hm, mul_comm]⟩
  have hdvd_of : ∀ i, 0 < i → α ^ i ∈ ℚ⟮ζ⟯ → d ∣ i := by
    intro i hi h
    have hg := pow_gcd_mem ha hk0 hα hmem h
    have := hmin _ (Nat.gcd_pos_of_pos_left _ hd0) hg
    have hle := Nat.gcd_le_left i hd0
    have : Nat.gcd d i = d := le_antisymm hle this
    rw [← this]; exact Nat.gcd_dvd_right _ _
  have key : ∀ q ∈ k.primeFactors, q ∣ m ↔ ∃ γ ∈ ℚ⟮ζ⟯, γ ^ q = a := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    rw [← pow_div_mem_iff ha hk0 hζ hα hq'.2.1 hq'.1.ne_zero]
    constructor
    · rintro ⟨t, rfl⟩
      have : k / q = d * t := by
        rw [hm, show d * (q * t) = q * (d * t) by ring,
          Nat.mul_div_cancel_left _ hq'.1.pos]
      rw [this, pow_mul]; exact pow_mem hmem _
    · intro h
      obtain ⟨t, ht⟩ := hdvd_of _ (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hq'.2.1)
        hq'.1.pos) h
      refine ⟨t, ?_⟩
      have h1 : k = q * (d * t) := by rw [← ht, Nat.mul_div_cancel' hq'.2.1]
      have : d * m = d * (q * t) := by rw [← hm, h1]; ring
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  have hM : kummerM a k = m := by
    rw [← Nat.prod_primeFactors_of_squarefree hmsq]
    unfold kummerM
    congr 1
    ext q
    rw [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hq, hqk, -⟩, hP⟩
      refine ⟨hq, (key q (Nat.mem_primeFactors.2 ⟨hq, hqk, hk0⟩)).2 ?_, hm0⟩
      by_cases h2 : q = 2
      · subst h2
        simp only [↓reduceIte] at hP
        exact (exists_sq_iff hk0 hζ).2 hP
      · simp only [h2, ↓reduceIte] at hP
        obtain ⟨c, hc⟩ := hP
        exact ⟨c, intCast_mem _ c, by rw [← hc]; push_cast; ring⟩
    · rintro ⟨hq, hqm, -⟩
      have hqk : q ∣ k := hqm.trans ⟨d, by rw [hm, mul_comm]⟩
      have hmem' := (key q (Nat.mem_primeFactors.2 ⟨hq, hqk, hk0⟩)).1 hqm
      refine ⟨⟨hq, hqk, hk0⟩, ?_⟩
      by_cases h2 : q = 2
      · subst h2
        simp only [↓reduceIte]
        exact (exists_sq_iff hk0 hζ).1 hmem'
      · simp only [h2, ↓reduceIte]
        obtain ⟨γ, hγ, hγq⟩ := hmem'
        exact exists_int_pow_of_mem_adjoin_zeta hk0 hζ hq h2 hγ hγq
  rw [hdeg, hM, hm]; ring

section CyclotomicQuadratic

private lemma adjoin_cyc_of_charZero {L : Type*} [Field L] [CharZero L] {n : ℕ} [NeZero n]
    {ζ : L} (hζ : IsPrimitiveRoot ζ n) : IsCyclotomicExtension {n} ℚ ℚ⟮ζ⟯ := by
  change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((hζ.isIntegral (NeZero.pos n)).tower_top (A := ℚ)).isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension ℚ

section Unramified
variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [CharZero L]
  [hL : IsCyclotomicExtension {n} ℚ L]

private lemma exists_aeval_of_isIntegral {ζ : L} (hζ : IsPrimitiveRoot ζ n) {x : L}
    (hx : IsIntegral ℤ x) : ∃ h : ℤ[X], aeval ζ h = x := by
  have := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ
  obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ {ζ})).1 hx
  have hy2 : (y : L) ∈ (aeval (R := ℤ) ζ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy2
  exact ⟨h, by rw [← hy]; exact hh⟩

omit [CharZero L] hL in
private lemma isIntegral_aeval {ζ : L} (hζ : IsPrimitiveRoot ζ n) (h : ℤ[X]) :
    IsIntegral ℤ (aeval ζ h) := by
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos n)
  have : aeval ζ h ∈ Algebra.adjoin ℤ {ζ} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨h, rfl⟩
  exact adjoin_le_integralClosure hint this

private lemma exists_eq_mul_of_sq_eq_mul {ζ : L} (hζ : IsPrimitiveRoot ζ n) {p : ℕ} (hp : p.Prime)
    (hpn : ¬ p ∣ n) {x y : L} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hxy : x ^ 2 = p * y) : ∃ z : L, IsIntegral ℤ z ∧ x = p * z := by
  obtain ⟨h, rfl⟩ := exists_aeval_of_isIntegral hζ hx
  obtain ⟨g, rfl⟩ := exists_aeval_of_isIntegral hζ hy
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos n)
  have hmin : minpoly ℤ ζ = cyclotomic n ℤ := (cyclotomic_eq_minpoly hζ (NeZero.pos n)).symm
  have hdvd : cyclotomic n ℤ ∣ h ^ 2 - C (p : ℤ) * g := by
    rw [← hmin]; apply minpoly.isIntegrallyClosed_dvd hint; simp [hxy]
  have := Fact.mk hp
  have hdvd' : cyclotomic n (ZMod p) ∣ (h.map (Int.castRingHom (ZMod p))) ^ 2 := by
    have := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdvd
    simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic] using this
  have hn0 : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpn
  have hsq : Squarefree (cyclotomic n (ZMod p)) :=
    ((X_pow_sub_one_separable_iff.2 hn0).of_dvd (cyclotomic.dvd_X_pow_sub_one n _)).squarefree
  obtain ⟨q, hq⟩ := (hsq.dvd_pow_iff_dvd two_ne_zero).1 hdvd'
  obtain ⟨q', rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective _) q
  have hker : (h - cyclotomic n ℤ * q').map (Int.castRingHom (ZMod p)) = 0 := by
    simp [hq, map_cyclotomic]
  have hcoeff : ∀ i, (p : ℤ) ∣ (h - cyclotomic n ℤ * q').coeff i := fun i => by
    have := congrArg (fun f => f.coeff i) hker
    simp only [Polynomial.coeff_map, coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨r, hr⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hcoeff
  refine ⟨aeval ζ r, isIntegral_aeval hζ r, ?_⟩
  have := congrArg (aeval ζ) hr
  have hcyc : aeval ζ (cyclotomic n ℤ) = 0 := by rw [← hmin]; exact minpoly.aeval ℤ ζ
  simp only [map_sub, map_mul, hcyc, zero_mul, sub_zero, map_natCast] at this
  exact this

omit [NeZero n] hL in
private lemma dvd_of_eq_mul_isIntegral {c m : ℤ} (hm : m ≠ 0) {z : L} (hz : IsIntegral ℤ z)
    (h : (c : L) = m * z) : m ∣ c := by
  have hzq : z = algebraMap ℚ L ((c : ℚ) / m) := by
    have hm' : (m : L) ≠ 0 := by exact_mod_cast hm
    rw [map_div₀, map_intCast, map_intCast, h]; field_simp
  rw [hzq] at hz
  have hq : IsIntegral ℤ ((c : ℚ) / m) :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ L).restrictScalars ℤ)
      (algebraMap ℚ L).injective).1 hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  refine ⟨y, ?_⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have : (c : ℚ) = m * y := by rw [algebraMap_int_eq, eq_intCast] at hy; rw [hy]; field_simp
  exact_mod_cast this

theorem mod_four_and_dvd_of_sq_eq {ζ : L} (hζ : IsPrimitiveRoot ζ n) (hn : Odd n) {a₀ : ℤ}
    (h₀ : Squarefree a₀) {β : L} (hβ : β ^ 2 = a₀) : a₀ % 4 = 1 ∧ a₀.natAbs ∣ n := by
  have hβi : IsIntegral ℤ β :=
    ⟨X ^ 2 - C a₀, monic_X_pow_sub_C _ two_ne_zero, by rw [← aeval_def]; simp [hβ]⟩
  have hprime : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a₀ → p ∣ n := by
    intro p hp hpa
    by_contra hpn
    obtain ⟨e, he⟩ := hpa
    obtain ⟨z, hz, hβz⟩ := exists_eq_mul_of_sq_eq_mul hζ hp hpn hβi
      (y := (e : L)) (by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L e)))
      (by rw [hβ, he]; push_cast; ring)
    have h2 : ((p : ℤ) * p) ∣ a₀ := by
      refine dvd_of_eq_mul_isIntegral
        (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)) (hz.pow 2) ?_
      rw [← hβ, hβz]; push_cast; ring
    have := h₀ p h2
    rw [Int.isUnit_iff] at this
    have := hp.two_le
    omega
  have hodd : ¬ (2 : ℤ) ∣ a₀ := fun h2 =>
    (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (hprime 2 Nat.prime_two (by exact_mod_cast h2)))
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, a₀ = 2 * t + 1 := ⟨a₀ / 2, by omega⟩
    have h2n : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h)
    have hti : IsIntegral ℤ (((t + 1 : ℤ) : L)) := by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (t + 1)))
    obtain ⟨z, hz, h1z⟩ := exists_eq_mul_of_sq_eq_mul hζ Nat.prime_two h2n
      (isIntegral_one.add hβi) (hti.add hβi)
      (x := 1 + β) (y := ((t + 1 : ℤ) : L) + β) (by
        rw [add_sq, hβ, ht]; push_cast; ring)
    have h4 : (4 : ℤ) ∣ a₀ - 1 := by
      refine dvd_of_eq_mul_isIntegral (by norm_num) ((hz.pow 2).sub hz) ?_
      have hβ' : β = 2 * z - 1 := by push_cast at h1z; linear_combination h1z
      have : (a₀ : L) = (2 * z - 1) ^ 2 := by rw [← hβ, hβ']
      push_cast; rw [this]; ring
    omega
  · have hsq : Squarefree a₀.natAbs := Int.squarefree_natAbs.2 h₀
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      fun p hp => hprime p (Nat.prime_of_mem_primeFactors hp) ?_
    exact Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)

end Unramified

section GaussSum
open ZMod in
lemma exists_sq_eq_chi_four_mul {L : Type*} [Field L] [CharZero L] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    ∃ g : L, g ^ 2 = ((χ₄ (p : ZMod 4) * p : ℤ) : L) := by
  have := Fact.mk hp
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hL : ringChar L ≠ 2 := by rw [ringChar.eq_zero]; norm_num
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom L)
  have hχ₁ : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
    refine MulChar.ne_one_iff.mpr ⟨a, ?_⟩
    simpa only [MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg, Int.cast_one, χ] using
      Ring.neg_one_ne_one_of_char_ne_two hL
  refine ⟨gaussSum χ (AddChar.zmodChar p ((IsPrimitiveRoot.iff_def ζ p).mp hζ).left), ?_⟩
  rw [gaussSum_sq hχ₁ ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p hζ)]
  simp [χ, quadraticChar_neg_one hF, ZMod.card]
end GaussSum

section CyclotomicField
variable {k : ℕ}

theorem mod_four_and_dvd_of_sq_eq' {L : Type*} [Field L] [CharZero L] (hk : Squarefree k)
    [hL : IsCyclotomicExtension {k} ℚ L] {a₀ : ℤ} (h₀ : Squarefree a₀) {β : L}
    (hβ : β ^ 2 = a₀) : a₀ % 4 = 1 ∧ a₀.natAbs ∣ k := by
  have : NeZero k := ⟨hk.ne_zero⟩
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ L
  set ζ := IsCyclotomicExtension.zeta k ℚ L
  obtain ⟨n, e, hn, he, hkne⟩ : ∃ n e, Odd n ∧ (e = 1 ∨ e = 2) ∧ k = e * n := by
    by_cases h2 : 2 ∣ k
    · obtain ⟨n, rfl⟩ := h2
      refine ⟨n, 2, Nat.not_even_iff_odd.1 fun ⟨m, hm⟩ => ?_, Or.inr rfl, rfl⟩
      have := hk 2 ⟨m, by rw [hm]; ring⟩
      exact absurd this (by decide)
    · exact ⟨k, 1, Nat.not_even_iff_odd.1 (fun h => h2 (even_iff_two_dvd.1 h)), Or.inl rfl,
        (one_mul k).symm⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hη : IsPrimitiveRoot (ζ ^ e) n := hζ.pow (NeZero.pos k) hkne
  have hζmem : ζ ∈ ℚ⟮ζ ^ e⟯ := by
    rcases he with rfl | rfl
    · simpa using mem_adjoin_simple_self ℚ ζ
    · have hneg : ζ ^ n = -1 := by
        have h1 : (ζ ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hkne]; exact hζ.pow_eq_one
        have h2 : ζ ^ n ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hn0 (by omega)
        have : (ζ ^ n - 1) * (ζ ^ n + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) h2
        · exact eq_neg_of_add_eq_zero_left h
      have : ζ = -((ζ ^ 2) ^ ((n + 1) / 2)) := by
        rw [← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.1 (hn.add_one)), pow_succ, hneg]
        ring
      have hmem : -((ζ ^ 2) ^ ((n + 1) / 2)) ∈ ℚ⟮ζ ^ 2⟯ :=
        neg_mem (pow_mem (mem_adjoin_simple_self ℚ (ζ ^ 2)) _)
      exact Eq.mpr (congrArg (fun x => x ∈ ℚ⟮ζ ^ 2⟯) this) hmem
  have hβmem : β ∈ ℚ⟮ζ ^ e⟯ := by
    have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ
    have : β ∈ Algebra.adjoin ℚ {ζ} := htop ▸ Algebra.mem_top
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hζmem) :
      Algebra.adjoin ℚ {ζ} ≤ (ℚ⟮ζ ^ e⟯).toSubalgebra) this
  have : NeZero n := ⟨hn0⟩
  have hcyc := adjoin_cyc_of_charZero hη
  have hη' : IsPrimitiveRoot (AdjoinSimple.gen ℚ (ζ ^ e)) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  obtain ⟨h1, h2⟩ := mod_four_and_dvd_of_sq_eq (hL := by convert hcyc) hη' hn h₀
    (β := ⟨β, hβmem⟩) (Subtype.ext (by simpa using hβ))
  exact ⟨h1, h2.trans ⟨e, by rw [hkne, mul_comm]⟩⟩

theorem mod_four_and_dvd_of_exists_sq (hk : Squarefree k) {a₀ : ℤ} (h₀ : Squarefree a₀)
    {β : CyclotomicField k ℚ} (hβ : β ^ 2 = a₀) : a₀ % 4 = 1 ∧ a₀.natAbs ∣ k := by
  have : NeZero k := ⟨hk.ne_zero⟩
  exact mod_four_and_dvd_of_sq_eq' hk
    (hL := CyclotomicField.isCyclotomicExtension k ℚ) h₀ hβ

open ZMod in
theorem exists_sq_of_mod_four (hk : k ≠ 0) {a₀ : ℤ} (h₀ : Squarefree a₀) (h4 : a₀ % 4 = 1)
    (hdvd : a₀.natAbs ∣ k) : ∃ β : CyclotomicField k ℚ, β ^ 2 = a₀ := by
  have : NeZero k := ⟨hk⟩
  let _ : Algebra ℚ (CyclotomicField k ℚ) := CyclotomicField.algebra k ℚ
  set F := CyclotomicField k ℚ
  have hζ := IsCyclotomicExtension.zeta_spec k ℚ F
  set ζ := IsCyclotomicExtension.zeta k ℚ F
  set s := a₀.natAbs.primeFactors
  have hg : ∀ p ∈ s, ∃ g : F, g ^ 2 = ((χ₄ (p : ZMod 4) * p : ℤ) : F) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpk : p ∣ k := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : (2 : ℤ) ∣ a₀ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
      omega
    obtain ⟨m, hm⟩ := hpk
    exact exists_sq_eq_chi_four_mul hp' hp2 (hζ.pow (NeZero.pos k) (by rw [hm, mul_comm]))
  choose! g hg' using hg
  refine ⟨∏ p ∈ s, g p, ?_⟩
  rw [← Finset.prod_pow, Finset.prod_congr rfl hg', ← Int.cast_prod]
  congr 1
  have hsq : Squarefree a₀.natAbs := Int.squarefree_natAbs.2 h₀
  rw [Finset.prod_mul_distrib, ← map_prod, ← Nat.cast_prod, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hsq, χ₄_nat_eq_if_mod_four]
  have habs := Int.natAbs_eq a₀
  generalize a₀.natAbs = m at habs ⊢
  rcases habs with h | h
  · have : m % 4 = 1 := by omega
    have h2 : m % 2 = 1 := by omega
    simp only [h2, this]
    norm_num
    omega
  · have : m % 4 = 3 := by omega
    have h2 : m % 2 = 1 := by omega
    simp only [h2, this]
    norm_num
    omega

end CyclotomicField

theorem exists_sq_cyclotomicField_iff {a a₀ c : ℤ} (ha : ¬ IsSquare a) (h₀ : Squarefree a₀)
    (hac : a = a₀ * c ^ 2) {k : ℕ} (hk : Squarefree k) :
    (∃ β : CyclotomicField k ℚ, β ^ 2 = a) ↔ a₀ % 4 = 1 ∧ a₀.natAbs ∣ k := by
  have hc : c ≠ 0 := by
    rintro rfl; exact ha ⟨0, by simp [hac]⟩
  have hc' : (c : CyclotomicField k ℚ) ≠ 0 := by exact_mod_cast hc
  constructor
  · rintro ⟨β, hβ⟩
    refine mod_four_and_dvd_of_exists_sq hk h₀ (β := β / c) ?_
    rw [div_pow, hβ, hac]; push_cast; field_simp
  · rintro ⟨h4, hdvd⟩
    obtain ⟨β, hβ⟩ := exists_sq_of_mod_four hk.ne_zero h₀ h4 hdvd
    exact ⟨β * c, by rw [mul_pow, hβ, hac]; push_cast; ring⟩

end CyclotomicQuadratic

/-- Signed power equivalence for ANY `a = b ^ m`, `Odd m`, `b` not a nontrivial power in `ℤ`. -/
lemma int_pow_iff_dvd {a b : ℤ} {m q : ℕ} (ha : a = b ^ m) (hm1 : 1 ≤ m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u) (hq : q.Prime) (hq2 : q ≠ 2) :
    (∃ c : ℤ, c ^ q = a) ↔ q ∣ m := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hnp 0 2 (by decide) (by simp)
  constructor
  · rintro ⟨c, hc⟩
    have hnsq_false : True := trivial
    by_contra hn
    have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hm0 : m ≠ 0 := by omega
    have hcop : q.Coprime m := hq.coprime_iff_not_dvd.mpr hn
    have hpow : b.natAbs ^ m = c.natAbs ^ q := by
      have := congrArg Int.natAbs (ha.symm.trans hc.symm)
      simpa only [Int.natAbs_pow] using this
    obtain ⟨v₀, hv₀, -⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop.symm hpow
    have hsign_pow : (b.sign) ^ q = b.sign := by
      rcases Int.lt_trichotomy b 0 with hlt | rfl | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt, hqodd.neg_one_pow]
      · exact absurd rfl hb0
      · rw [Int.sign_eq_one_of_pos hgt, one_pow]
    let v : ℤ := b.sign * (v₀ : ℤ)
    have hvq : v ^ q = b := by
      dsimp [v]
      rw [mul_pow, hsign_pow, ← Nat.cast_pow, ← hv₀, Int.sign_mul_natAbs]
    exact hnp v q hq.one_lt hvq.symm
  · rintro ⟨t, rfl⟩
    exact ⟨b ^ t, by rw [ha, ← pow_mul, mul_comm]⟩

/-- General Kummer degree formula for EVERY valid base `a : ℤ`. -/
theorem degree_weight_general {a b b₀ s : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare a) (ha : a = b ^ m) (hm1 : 1 ≤ m) (hmodd : Odd m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hbs : b = b₀ * s ^ 2) (hsq : Squarefree b₀)
    (Q : Finset Nat.Primes) :
    1 / (kummerDegree a (Artin.FiniteLevel.level Q) : ℝ) =
      (if b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ Artin.FiniteLevel.level Q ∧ twoPrime ∈ Q
        then 2 else 1) * ∏ q ∈ Q, (if q.val ∣ m then 1 / (q.val - 1 : ℝ)
          else 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))) := by
  let k := Artin.FiniteLevel.level Q
  let w (q : Nat.Primes) : ℝ :=
    if q.val ∣ m then 1 / (q.val - 1 : ℝ) else 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))
  change 1 / (kummerDegree a k : ℝ) = _
  have ha0 : a ≠ 0 := by rintro rfl; exact hnsq ⟨0, by simp⟩
  have hoddMod : ¬ 2 ∣ m := Nat.not_even_iff_odd.mpr hmodd ∘ even_iff_two_dvd.mpr
  obtain ⟨t, ht⟩ := hmodd
  have hasq : a = b₀ * (s * b ^ t) ^ 2 := by
    rw [ha, ht, pow_succ', hbs]; ring
  have hquad : (∃ β : CyclotomicField k ℚ, β ^ 2 = a) ↔
      b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k := by
    have he := exists_sq_cyclotomicField_iff hnsq hsq hasq (Artin.FiniteLevel.squarefree_level Q)
    rw [he]
    rfl
  let primeVal (q : Nat.Primes) := q.val
  have hfac : k.primeFactors = Q.image primeVal := by
    have he : k = ∏ p ∈ Q.image primeVal, p := by
      rw [Finset.prod_image (g := primeVal) (fun _ _ _ _ h => Subtype.ext h)]; rfl
    rw [he, Nat.primeFactors_prod]
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  let extra := b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ k
  let e : ℕ := if extra ∧ twoPrime ∈ Q then 2 else 1
  have heq : kummerM a k = e * ∏ q ∈ Q, (if q.val ∣ m then q.val else 1) := by
    rw [kummerM, Finset.prod_filter, hfac,
      Finset.prod_image (g := primeVal) (fun _ _ _ _ h => Subtype.ext h)]
    dsimp only [primeVal]
    have hterm (q : Nat.Primes) : (if (if q.val = 2 then ∃ β : CyclotomicField k ℚ, β ^ 2 = a
        else ∃ c : ℤ, c ^ q.val = a) then q.val else 1) =
        (if q = twoPrime then (if extra then 2 else 1) else 1) * (if q.val ∣ m then q.val else 1) := by
      by_cases h2 : q = twoPrime
      · subst q
        change (if (if (2 : ℕ) = 2 then _ else _) then 2 else 1) =
          (if twoPrime = twoPrime then (if extra then 2 else 1) else 1) * (if 2 ∣ m then 2 else 1)
        simp only [↓reduceIte, hoddMod, mul_one]
        exact if_congr hquad rfl rfl
      · have hn : q.val ≠ 2 := fun h => h2 (Subtype.ext h)
        simp only [hn, h2, ↓reduceIte, one_mul]
        exact if_congr (int_pow_iff_dvd ha hm1 hnp q.property hn) rfl rfl
    calc
      _ = ∏ q ∈ Q, (if q = twoPrime then (if extra then 2 else 1) else 1) *
          (if q.val ∣ m then q.val else 1) := Finset.prod_congr rfl (fun q _ => hterm q)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        by_cases hx : extra <;> by_cases h2 : twoPrime ∈ Q <;> simp [e, hx, h2]
  have hdeg := kummerDegree_mul_kummerM ha0 (Artin.FiniteLevel.squarefree_level Q)
  rw [heq, Artin.FiniteLevel.degree_prod] at hdeg
  have hreal := congrArg (fun n : ℕ => (n : ℝ)) hdeg
  have subcast (q : Nat.Primes) : ((q.val - 1 : ℕ) : ℝ) = (q.val : ℝ) - 1 := by
    rw [Nat.cast_sub q.property.one_le, Nat.cast_one]
  simp only [Nat.cast_prod, Nat.cast_mul, subcast] at hreal
  have hpos : (0 : ℝ) < ∏ q ∈ Q, ((q.val : ℝ) * ((q.val : ℝ) - 1)) := by
    apply Finset.prod_pos; intro q _
    have : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
    positivity
  have hdn : (kummerDegree a k : ℝ) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hreal; linarith
  have hw (q : Nat.Primes) : w q = ((if q.val ∣ m then q.val else 1 : ℕ) : ℝ) /
      ((q.val : ℝ) * ((q.val : ℝ) - 1)) := by
    have : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
    dsimp [w]
    split_ifs <;> push_cast <;> field_simp
  rw [Finset.prod_congr rfl (fun q _ => hw q), Finset.prod_div_distrib]
  have he : (if b₀ ≡ 1 [ZMOD 4] ∧ b₀.natAbs ∣ Artin.FiniteLevel.level Q ∧ twoPrime ∈ Q
      then (2 : ℝ) else 1) = (e : ℝ) := by
    simp [e, extra, k, and_assoc]
  rw [he, ← mul_div_assoc, div_eq_div_iff hdn hpos.ne']
  simpa [mul_comm, mul_left_comm, mul_assoc] using hreal.symm

end ArtinAllBases.KummerGeneral
