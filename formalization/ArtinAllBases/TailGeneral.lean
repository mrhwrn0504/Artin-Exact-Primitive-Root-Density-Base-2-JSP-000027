import ArtinTwo.Tail
import ArtinAllBases.BaseDecomposition

/-!
# General-Base Hooley Tail Estimate

Extends `ArtinTwo.Tail` from non-powers to EVERY valid base `a : ℤ` (`¬ IsSquare a ∧ a ≠ -1`),
reusing the public Dedekind-zeta Riesz-mean estimate, Kummer discriminant bound, Brun–Titchmarsh
upper sieve, and large-range bound from `ArtinTwo.Tail`.
-/

noncomputable section

open scoped Classical BigOperators Topology

namespace ArtinAllBases.TailGeneral

open Real Filter Finset NumberField Polynomial IntermediateField
open TailArtin.Kummer OMA.HooleyTail ArtinPrimitiveRootsConjecture

/-- Exact Kummer degree at prime `q` assuming only `∀ n : ℤ, a ≠ n ^ q`. -/
theorem prime_kummer_degree_of_not_pow {a : ℤ} {q : ℕ} (hq : q.Prime)
    (ha : a ≠ 0) (hn : ∀ n : ℤ, a ≠ n ^ q) :
    TailArtin.kummerDegree a q = q * (q - 1) := by
  obtain ⟨α, hα⟩ := exists_root ha hq.ne_zero
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot ha hq.ne_zero
  have hab := kummerDegree_eq_totient_mul ha hq.ne_zero hζ hα
  rw [Nat.totient_prime hq] at hab
  have hirr := X_pow_sub_C_irreducible_of_prime hq (fun b (hb : b ^ q = (a : ℚ)) => by
    obtain ⟨d, hd⟩ := exists_int_pow_of_rat_pow hq.ne_zero hb
    exact hn d hd.symm)
  have hmin : minpoly ℚ α = X ^ q - C (a : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα])
      (monic_X_pow_sub_C _ hq.ne_zero)).symm
  have hdiv := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  rw [hmin, natDegree_X_pow_sub_C] at hdiv
  change q ∣ Artin.kummerDegree a q at hdiv
  rw [hab] at hdiv
  have hd := (hq.dvd_mul.mp hdiv).resolve_left (by
    intro e
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) e
    have := hq.two_le
    omega)
  have hle := natDegree_minpoly_le (ζ := ζ) (α := α) hq.pos
    (by rw [hα]; exact intCast_mem _ a)
  have he := le_antisymm hle
    (Nat.le_of_dvd (minpoly.natDegree_pos (isIntegral_root (ζ := ζ) (α := α))) hd)
  change Artin.kummerDegree a q = _
  rw [hab, he, Nat.mul_comm]

/-- Hooley small-range bound for any prime `q` not dividing the power exponent of `a`. -/
theorem witnessPrimes_bound_of_not_pow (a : ℤ) (ha : a ≠ 0)
    (herh : HooleyHypothesis a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x q : ℕ, 4 ≤ log x → a.natAbs ≤ x → q.Prime → q ≤ x →
      (∀ n : ℤ, a ≠ n ^ q) →
      ((witnessPrimes a q x).card : ℝ) * log x ≤
        (16 / 3 : ℝ) * x / ((q : ℝ) * (q - 1)) + C * √(x : ℝ) * (log x) ^ 3 := by
  obtain ⟨B, hB, hcount⟩ := uniform_primeIdeal_count
  refine ⟨8 * B, by positivity, ?_⟩
  intro x q hx hax hq hqx hn
  let K := KField a q
  let : NumberField K := NumberField.of_module_finite ℚ K
  let n : ℝ := Module.finrank ℚ K
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hψ := hcount K (herh q hq.squarefree) x hx
  have hdeg : n = (q : ℝ) * (q - 1) := by
    change (TailArtin.kummerDegree a q : ℝ) = _
    rw [prime_kummer_degree_of_not_pow hq ha hn, Nat.cast_mul,
      Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  have hd := prime_kummer_discr ha hq
  have hDpos : (0 : ℝ) < (NumberField.discr K).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hq.pos.trans_le hqx
  have hD : log (NumberField.discr K).natAbs ≤ 3 * n * log x := by
    have h : ((NumberField.discr K).natAbs : ℝ) ≤
        ((x : ℝ) ^ 3) ^ TailArtin.kummerDegree a q := by
      apply (show ((NumberField.discr K).natAbs : ℝ) ≤
        ((q : ℝ) ^ 2 * a.natAbs) ^ TailArtin.kummerDegree a q by exact_mod_cast hd).trans
      apply pow_le_pow_left₀ (by positivity)
      rw [pow_succ (x : ℝ) 2]
      gcongr
    have H := log_le_log hDpos h
    rw [log_pow, log_pow] at H
    change _ ≤ n * (3 * log x) at H
    linarith
  let S := witnessPrimes a q x
  have hsum : (S.card : ℝ) * (n * log x / 2) ≤
      ∑ p ∈ Icc 1 x, TailElliott.idealMangoldt K p := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum (g := fun p => TailElliott.idealMangoldt K p) ?_).trans
    · exact sum_le_sum_of_subset_of_nonneg (fun p hp => by
        have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
        exact mem_Icc.mpr ⟨h.2.pos, h.1⟩) (fun p _ _ => TailElliott.idealMangoldt_nonneg K p)
    · intro p hp
      obtain ⟨h, hs, ha', hd', hw⟩ := mem_filter.mp hp
      have hprime := (Nat.mem_primesLE.mp h).2
      have H := TailElliott.kummer_prime_coefficient hprime hq ha' hd' hw
      change TailElliott.idealMangoldt K p = n * log p at H
      rw [H]
      have hh := log_le_log (sqrt_pos.mpr hx0) hs.le
      rw [log_sqrt hx0.le] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh hnpos.le]
  have hh := hsum.trans hψ
  have hE : log (NumberField.discr K).natAbs + n ≤ 4 * n * log x := by
    nlinarith [mul_le_mul_of_nonneg_left hx hnpos.le]
  have hprod := mul_le_mul_of_nonneg_left hE (show 0 ≤ B * √(x : ℝ) * (log x) ^ 2 by positivity)
  rw [← hdeg]
  apply (mul_le_mul_iff_left₀ hnpos).mp
  rw [add_mul, div_mul_cancel₀ _ hnpos.ne']
  change (S.card : ℝ) * (n * log x / 2) ≤
    8 / 3 * (x : ℝ) + B * √(x : ℝ) * (log x) ^ 2 * (log (NumberField.discr K).natAbs + n) at hh
  change (S.card : ℝ) * log x * n ≤ _
  linarith only [hh, hprod]

private theorem summable_wMain : Summable wMain := by
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with q hq
  have h : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) - 1 := by linarith
  rw [wMain, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ (q : ℝ))]

theorem small_range_sum_general {a : ℤ} (ha0 : a ≠ 0) {m : ℕ}
    (hn : ∀ q : ℕ, q.Prime → q ∉ m.primeFactors → ∀ n : ℤ, a ≠ n ^ q)
    (herh : HooleyHypothesis a) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ x : ℕ in atTop,
      (∑ q ∈ smallQs x P, ((witnessPrimes a q x).card : ℝ)) * log x < η * x := by
  obtain ⟨C, hC, hbound⟩ := witnessPrimes_bound_of_not_pow a ha0 herh
  obtain ⟨T, hT⟩ := summable_iff_vanishing_norm.mp summable_wMain (η / 12) (by positivity)
  filter_upwards [eventually_ge_atTop (T.subtype Nat.Prime),
    eventually_ge_atTop (m.primeFactors.subtype Nat.Prime)] with P hP hPm
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun x : ℕ => C / (log x) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht)
  filter_upwards [ht.eventually_ge_atTop 4, eventually_ge_atTop a.natAbs,
    eventually_ge_atTop 2, hlim.eventually_lt_const (show 0 < η / 2 by positivity)] with
    x hx ha hx2 herr
  change 4 ≤ log (x : ℝ) at hx
  let Q := smallQs x P
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hL : 0 < log x := by linarith
  have hcut : 0 ≤ lowerCut x := by dsimp [lowerCut]; positivity
  have hcut' : lowerCut x ≤ x := by
    apply (div_le_self (sqrt_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ log x))).trans
      (sqrt_le_self_iff.mpr (Or.inr hx'))
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ q ≤ x := by
    have h := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    exact ⟨h.2, by exact_mod_cast ((Nat.le_floor_iff hcut).mp h.1).trans hcut'⟩
  have hdis : Disjoint Q T := by
    apply Finset.disjoint_left.mpr
    intro q hq ht'
    let r : Nat.Primes := ⟨q, (hQ q hq).1⟩
    have hr : r ∈ T.subtype Nat.Prime := mem_subtype.mpr ht'
    exact (mem_filter.mp hq).2 (mem_image.mpr ⟨r, hP hr, rfl⟩)
  have hm := (le_abs_self _).trans_lt (hT Q hdis)
  have hc : (Q.card : ℝ) ≤ lowerCut x := by
    have hsub : Q ⊆ Icc 1 ⌊lowerCut x⌋₊ := fun q hq => by
      have h := Nat.mem_primesLE.mp (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨h.2.pos, h.1⟩
    have hcard := card_le_card hsub
    simp only [Nat.card_Icc] at hcard
    have hcard : Q.card ≤ ⌊lowerCut x⌋₊ := by omega
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hcut)
  have hs (q : ℕ) (hq : q ∈ Q) : ((witnessPrimes a q x).card : ℝ) * log x ≤
      (16 / 3 : ℝ) * x * wMain q + C * √(x : ℝ) * (log x) ^ 3 := by
    have hp := (hQ q hq).1
    have hex : q ∉ m.primeFactors := fun h => (mem_filter.mp hq).2
      (mem_image.mpr ⟨⟨q, hp⟩, hPm (mem_subtype.mpr h), rfl⟩)
    simpa [wMain, div_eq_mul_inv] using hbound x q hx ha hp (hQ q hq).2 (hn q hp hex)
  rw [sum_mul]
  apply (sum_le_sum hs).trans_lt
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ C * √(x : ℝ) * (log x) ^ 3 by positivity)
  have heq : lowerCut x * (C * √(x : ℝ) * (log x) ^ 3) = (C / (log x) ^ 2) * x := by
    rw [lowerCut]; field_simp; nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (x : ℝ))]
  rw [heq] at hmul
  have he := mul_lt_mul_of_pos_right herr (by linarith : 0 < (x : ℝ))
  have he' := mul_lt_mul_of_pos_left hm (show 0 < (16 / 3 : ℝ) * x by positivity)
  nlinarith only [he, he', hmul, mul_pos hη (by linarith : 0 < (x : ℝ))]

private theorem badPrimes_card_general (a : ℤ) (P : Finset Nat.Primes) (x : ℕ) :
    ((badPrimes a P x).card : ℝ) ≤ √(x : ℝ) + ∑ q ∈ smallQs x P, ((witnessPrimes a q x).card : ℝ) +
      ∑ q ∈ midQs x, (TailArtin.BrunTitchmarsh.primeCountAP q x : ℝ) + (largeRange a x).card := by
  let S := Icc 1 ⌊√(x : ℝ)⌋₊
  let A := (smallQs x P).biUnion fun q => witnessPrimes a q x
  let ap (q : ℕ) := (range (x + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]
  let B := (midQs x).biUnion ap
  have hsub : badPrimes a P x ⊆ S ∪ A ∪ B ∪ largeRange a x := by
    intro p hp
    obtain ⟨hpx, hp', ha, q, hq, hd, hw⟩ := mem_filter.mp hp
    simp only [mem_union]
    by_cases hs : (p : ℝ) ≤ √(x : ℝ)
    · exact Or.inl (Or.inl (Or.inl (mem_Icc.mpr ⟨hp'.pos, Nat.le_floor hs⟩)))
    by_cases hl : (q.val : ℝ) ≤ lowerCut x
    · apply Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val, ?_, ?_⟩)))
      · apply mem_filter.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hl, q.property⟩, ?_⟩
        rintro he
        obtain ⟨r, hr, hrq⟩ := mem_image.mp he
        exact hq ((Subtype.ext hrq : r = q) ▸ hr)
      · exact mem_filter.mpr ⟨hpx, lt_of_not_ge hs, ha, hd, hw⟩
    by_cases hu : (q.val : ℝ) ≤ upperCut x
    · apply Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val, ?_, ?_⟩))
      · apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hu⟩, q.property⟩
        exact (Nat.floor_lt (by dsimp [lowerCut]; positivity)).mpr (lt_of_not_ge hl)
      · exact mem_filter.mpr ⟨mem_range.mpr (by have := (Nat.mem_primesLE.mp hpx).1; omega),
          hp', ((Nat.modEq_iff_dvd' hp'.one_lt.le).mpr hd).symm⟩
    · exact Or.inr (mem_filter.mpr ⟨hpx, q, lt_of_not_ge hu, hd, hw⟩)
  have hU := card_le_card hsub
  have hA : A.card ≤ ∑ q ∈ smallQs x P, (witnessPrimes a q x).card := card_biUnion_le
  have hB : B.card ≤ ∑ q ∈ midQs x, (ap q).card := card_biUnion_le
  have hS : S.card = ⌊√(x : ℝ)⌋₊ := by simp [S]
  have he : (badPrimes a P x).card ≤ ⌊√(x : ℝ)⌋₊ + ∑ q ∈ smallQs x P, (witnessPrimes a q x).card +
      ∑ q ∈ midQs x, (ap q).card + (largeRange a x).card := by
    have := card_union_le (S ∪ A ∪ B) (largeRange a x)
    have := card_union_le (S ∪ A) B
    have := card_union_le S A
    omega
  have hep (q : ℕ) : (ap q).card = TailArtin.BrunTitchmarsh.primeCountAP q x := by
    simp [ap, TailArtin.BrunTitchmarsh.primeCountAP]
  simp_rw [hep] at he
  apply (Nat.cast_le (α := ℝ).mpr he).trans
  push_cast
  gcongr
  exact Nat.floor_le (sqrt_nonneg _)

theorem tail_relative_general (a : ℤ) (ha : 1 < a.natAbs) {m : ℕ}
    (hn : ∀ q : ℕ, q.Prime → q ∉ m.primeFactors → ∀ n : ℤ, a ≠ n ^ q)
    (herh : HooleyHypothesis a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ x : ℕ in atTop,
      ((badPrimes a P x).card : ℝ) / x.primeCounting < ε := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  let c := log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let η := ε * c / 5
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [small_range_sum_general ha0 hn herh η hη] with P hP
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hm := hL.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < η / 61440000 by positivity))
  have hs := hNat.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound hη)
  filter_upwards [hP, prime_counting_lower, largeRange_relative a ha (ε / 4) (by positivity),
    hm, hs, hL.eventually_ge_atTop 4096, eventually_ge_atTop 2] with
    x hsmall hcount hlarge hmid hsqrt hx hx2
  change 4096 ≤ log x at hx
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hl : 0 < log x := by linarith
  have hπ : 0 < (x.primeCounting : ℝ) := by
    change (x : ℝ) * c ≤ (x.primeCounting : ℝ) * log x at hcount
    by_contra! h
    exact (mul_pos hx0 hc).not_ge (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h hl.le))
  rw [div_lt_iff₀ hπ] at hlarge ⊢
  change ‖log (log x)‖ ≤ η / 61440000 * ‖log (x : ℝ)‖ at hmid
  rw [Real.norm_of_nonneg hl.le] at hmid
  have hmid' := (le_abs_self _).trans hmid
  change ‖log x‖ ≤ η * ‖(x : ℝ) ^ (1 / 2 : ℝ)‖ at hsqrt
  rw [← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg hl.le] at hsqrt
  have hs' := mul_le_mul_of_nonneg_left hsqrt (sqrt_nonneg (x : ℝ))
  have hsr : √(x : ℝ) * log x ≤ η * x := by nlinarith [Real.sq_sqrt hx0.le]
  have hBT := middle_estimate hx
    (fun q hq hqx => TailArtin.BrunTitchmarsh.primeCountAP_le q hq x hqx)
  have hmidBound : (∑ q ∈ midQs x, (TailArtin.BrunTitchmarsh.primeCountAP q x : ℝ)) * log x ≤ η * x := by
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [le_div_iff₀ (sq_pos_of_pos hl)] at hBT
    nlinarith only [hBT, mul_le_mul_of_nonneg_left hmid' (show 0 ≤ 61440000 * (x : ℝ) by positivity)]
  have hc' := mul_le_mul_of_nonneg_left hcount (show 0 ≤ ε by positivity)
  have hb := mul_le_mul_of_nonneg_right (badPrimes_card_general a P x) hl.le
  apply (mul_lt_mul_iff_left₀ hl).mp
  dsimp [η, c] at hsr hmidBound hsmall
  nlinarith only [hb, hsr, hmidBound, hsmall, hc', mul_lt_mul_of_pos_right hlarge hl,
    mul_pos (mul_pos hε hπ) hl]

/-- Tail estimate in `Set.partialDensity` form for every valid base `a : ℤ`. -/
theorem tail_partialDensity_general {a b : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare a) (hne : a ≠ -1) (ha : a = b ^ m) (hm1 : 1 ≤ m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u)
    (hRH : HooleyHypothesis a) :
    ∀ ε > (0 : ℝ), ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ x : ℕ in atTop,
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧ ∃ q : Nat.Primes, q ∉ P ∧ q.val ∣ p - 1 ∧
        (a : ZMod p) ^ ((p - 1) / q.val) = 1}.partialDensity {p | p.Prime} x < ε := by
  intro ε hε
  have ha_abs := one_lt_natAbs_of_valid hnsq hne
  have hn := not_prime_pow_outside hnsq ha hm1 hnp
  filter_upwards [tail_relative_general a ha_abs hn hRH ε hε] with P hP
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  apply eventually_atTop.mpr
  refine ⟨N + 1, ?_⟩
  intro x hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  have hden : ({p : ℕ | p.Prime} ∩ Set.Iio (n + 1)) = (n.primesLE : Set ℕ) := by
    ext p
    simp [Nat.mem_primesLE, and_comm]
  have hnum : (badSet a P ∩ {p : ℕ | p.Prime}) ∩ Set.Iio (n + 1) = (badPrimes a P n : Set ℕ) := by
    ext p
    simp only [badPrimes, Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE,
      Set.mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq, Nat.lt_succ_iff]
    tauto
  change (badSet a P).partialDensity {p | p.Prime} (n + 1) < ε
  rw [Set.partialDensity, hden, hnum, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Nat.primesLE_card_eq_primeCounting]
  exact hN n (by omega)

end ArtinAllBases.TailGeneral
