import ArtinAllBases.Definitions
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Canonical Base Decomposition, Degenerate Cases, and Positivity of the Density

1. `S_subset_of_isSquare_or_eq_neg_one` and `density_zero_of_isSquare_or_neg_one`:
   every square or `-1` has primitive-root primes contained in `{2, 3}`, hence density `0`.
2. `canonical_decomposition`: every `a : ℤ` with `¬ IsSquare a ∧ a ≠ -1` has a unique
   maximal representation `a = b ^ m` with `m = maxOddExponent a` odd, `1 ≤ m`, `b` not a
   nontrivial power in `ℤ`, and `b = b₀ * s ^ 2` with `b₀ = signedSquarefreePart a` squarefree.
3. `artinDensity_pos`: `0 < artinDensity a` whenever `¬ IsSquare a ∧ a ≠ -1`, and conversely
   `artinDensity a = 0` when `IsSquare a ∨ a = -1`.
-/

open Filter
open scoped Classical BigOperators Topology

namespace ArtinAllBases

open ArtinPrimitiveRootsConjecture

/-- If `a` is a square or `-1`, every prime `p` for which `a` is a primitive root
modulo `p` belongs to `{2, 3}`. -/
theorem S_subset_of_isSquare_or_eq_neg_one {a : ℤ} (ha : IsSquare a ∨ a = -1) :
    S a ⊆ {2, 3} := by
  rintro p ⟨hp, hord⟩
  have := Fact.mk hp
  have h2 := hp.two_le
  by_contra hne
  have hp3 : 3 < p := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hne
    omega
  have hdvd : ∀ k : ℕ, 0 < k → (a : ZMod p) ^ k = 1 → p - 1 ≤ k := fun k hk h =>
    hord ▸ Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one h)
  rcases ha with ⟨r, rfl⟩ | rfl
  · by_cases hr : (r : ZMod p) = 0
    · simp [hr, orderOf_zero] at hord
      omega
    · have h1 := hdvd ((p - 1) / 2) (by omega) (by
        push_cast
        rw [← sq, ← pow_mul, Nat.mul_div_cancel' ((hp.even_sub_one (by omega)).two_dvd)]
        exact ZMod.pow_card_sub_one_eq_one hr)
      omega
  · have := hdvd 2 (by norm_num) (by simp)
    omega

/-- `p ∈ S a` holds iff `p` is prime and `a` is a primitive root modulo `p`. -/
theorem mem_S_iff_isPrimitiveRoot (a : ℤ) (p : ℕ) :
    p ∈ S a ↔ p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1) := by
  constructor
  · rintro ⟨hp, hord⟩
    refine ⟨hp, ?_⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨?_, fun l hl => hord ▸ orderOf_dvd_of_pow_eq_one hl⟩
    rw [← hord]
    exact pow_orderOf_eq_one _
  · rintro ⟨hp, hpr⟩
    exact ⟨hp, hpr.eq_orderOf.symm⟩

/-- Prime factors of a prime `p` equal `{p}`. -/
theorem primeFactors_eq_singleton_of_prime (p : ℕ) (hp : p.Prime) :
    p.primeFactors = {p} := by
  ext q
  rw [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hd, _⟩
    exact ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_rfl, hp.ne_zero⟩

/-- Any finite set of naturals has relative density `0` in the primes. -/
theorem hasDensity_zero_of_finite {T : Set ℕ} (hT : T.Finite) :
    T.HasDensity 0 {p | p.Prime} := by
  have hinf_primes : ({p : ℕ | p.Prime}).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨p, _, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, by omega⟩
  have hden_top : Tendsto (fun b : ℕ => (({p : ℕ | p.Prime} ∩ Set.Iio b).ncard : ℝ))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨K, hCK⟩ := exists_nat_ge C
    obtain ⟨s, hs, hcard⟩ := hinf_primes.exists_subset_card_eq K
    refine ⟨s.sup id + 1, fun b hb => ?_⟩
    have hsub : (s : Set ℕ) ⊆ {p : ℕ | p.Prime} ∩ Set.Iio b := by
      intro p hp
      refine ⟨hs hp, ?_⟩
      change p < b
      have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
      omega
    have hfin : ({p : ℕ | p.Prime} ∩ Set.Iio b).Finite :=
      (Set.finite_Iio b).inter_of_right _
    have hle : K ≤ ({p : ℕ | p.Prime} ∩ Set.Iio b).ncard := by
      calc K = s.card := hcard.symm
        _ = (s : Set ℕ).ncard := (Set.ncard_coe_finset s).symm
        _ ≤ ({p : ℕ | p.Prime} ∩ Set.Iio b).ncard := Set.ncard_le_ncard hsub hfin
    exact hCK.trans (by exact_mod_cast hle)
  have hnum_le : ∀ b : ℕ, (((T ∩ {p | p.Prime}) ∩ Set.Iio b).ncard : ℝ) ≤ (T.ncard : ℝ) := by
    intro b
    have hsub : (T ∩ {p | p.Prime}) ∩ Set.Iio b ⊆ T :=
      Set.inter_subset_left.trans Set.inter_subset_left
    exact_mod_cast Set.ncard_le_ncard hsub hT
  unfold Set.HasDensity Set.partialDensity
  refine squeeze_zero (fun b => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun b => div_le_div_of_nonneg_right (hnum_le b) (Nat.cast_nonneg _)) ?_
  exact tendsto_const_nhds.div_atTop hden_top

/-- Uniqueness of relative density in the primes. -/
theorem hasDensity_unique {T : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : T.HasDensity d₁ {p | p.Prime}) (h₂ : T.HasDensity d₂ {p | p.Prime}) :
    d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A set of naturals with positive relative density in the primes is infinite. -/
theorem infinite_of_hasDensity_pos {T : Set ℕ} {d : ℝ} (hd : 0 < d)
    (hT : T.HasDensity d {p | p.Prime}) : T.Infinite := by
  by_contra hfin
  have hfin' : T.Finite := not_not.mp hfin
  have h0 := hasDensity_unique hT (hasDensity_zero_of_finite hfin')
  linarith

/-- Degenerate bases (`IsSquare a ∨ a = -1`) have density `0` among primes. -/
theorem density_zero_of_isSquare_or_neg_one {a : ℤ} (ha : IsSquare a ∨ a = -1) :
    (S a).HasDensity 0 {p | p.Prime} :=
  hasDensity_zero_of_finite ((Set.toFinite {2, 3}).subset (S_subset_of_isSquare_or_eq_neg_one ha))

lemma one_lt_natAbs_of_valid {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    1 < a.natAbs := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hnsq ⟨0, by simp⟩
  have ha1 : a ≠ 1 := by rintro rfl; exact hnsq ⟨1, by simp⟩
  omega

lemma powerExponents_nonempty {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    (powerExponents a).Nonempty := by
  refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, a, pow_one a⟩⟩
  exact (one_lt_natAbs_of_valid hnsq hne).le

lemma maxOddExponent_pos {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    1 ≤ maxOddExponent a := by
  have hne' := powerExponents_nonempty hnsq hne
  have hdef : maxOddExponent a = (powerExponents a).max' hne' := by
    simp [maxOddExponent, hne']
  rw [hdef]
  have hm := Finset.max'_mem (powerExponents a) hne'
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1

lemma maxOddExponent_odd {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    Odd (maxOddExponent a) := by
  have hne' := powerExponents_nonempty hnsq hne
  have hm := Finset.max'_mem (powerExponents a) hne'
  have hdef : maxOddExponent a = (powerExponents a).max' hne' := by
    simp [maxOddExponent, hne']
  rw [hdef]
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hm).2
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  obtain ⟨t, ht⟩ := hev
  exact hnsq ⟨b ^ t, by rw [← hb, ht, ← two_mul, mul_comm, pow_mul, sq]⟩

lemma le_maxOddExponent_of_pow_eq {a b : ℤ} {k : ℕ}
    (hnsq : ¬ IsSquare a) (hne : a ≠ -1) (hk : 1 ≤ k) (hb : b ^ k = a) :
    k ≤ maxOddExponent a := by
  have ha1 : 1 < a.natAbs := one_lt_natAbs_of_valid hnsq hne
  have hbabs : 1 < b.natAbs := by
    by_contra hle
    have hnat : b.natAbs ^ k = a.natAbs := by rw [← hb, Int.natAbs_pow]
    have : b.natAbs = 0 ∨ b.natAbs = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, zero_pow (by omega)] at hnat; omega
    · rw [h1, one_pow] at hnat; omega
  have hka : k ≤ a.natAbs := by
    calc k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      _ ≤ b.natAbs ^ k := Nat.pow_le_pow_left hbabs _
      _ = a.natAbs := by rw [← hb, Int.natAbs_pow]
  have hmem : k ∈ powerExponents a :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hka⟩, b, hb⟩
  have hne' := powerExponents_nonempty hnsq hne
  have hdef : maxOddExponent a = (powerExponents a).max' hne' := by
    simp [maxOddExponent, hne']
  rw [hdef]
  exact Finset.le_max' _ k hmem

lemma natSquarefreePart_ne_zero {n : ℕ} (hn : n ≠ 0) : natSquarefreePart n ≠ 0 := by
  have hdef : natSquarefreePart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    simp [natSquarefreePart, hn]
  rw [hdef]
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma squarefree_natSquarefreePart {n : ℕ} (hn : n ≠ 0) : Squarefree (natSquarefreePart n) := by
  have hdef : natSquarefreePart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    simp [natSquarefreePart, hn]
  rw [hdef]
  have hdvd : (∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)) ∣ ∏ p ∈ n.primeFactors, p := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    have hmod : n.factorization p % 2 = 0 ∨ n.factorization p % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprod_sq : Squarefree (∏ p ∈ n.primeFactors, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    by_cases hmem : p ∈ n.primeFactors
    · rw [← Finset.mul_prod_erase n.primeFactors _ hmem,
        mul_dvd_mul_iff_left hp.ne_zero] at hpp
      obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd hpp
      rw [Finset.mem_erase] at hq
      exact hq.1.1 ((Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors hq.1.2)).mp hq.2).symm
    · have hd1 : p ∣ ∏ q ∈ n.primeFactors, q := (dvd_mul_right p p).trans hpp
      obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd hd1
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq.1)).mp hq.2
      exact hmem (heq ▸ hq.1)
  exact hprod_sq.squarefree_of_dvd hdvd

lemma nat_sq_mul_squarefreePart (n : ℕ) (hn : n ≠ 0) :
    ∃ s : ℕ, 0 < s ∧ n = natSquarefreePart n * s ^ 2 := by
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hs0 : 0 < s := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨s, hs0, ?_⟩
  have h1 : s ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hdef : natSquarefreePart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    simp [natSquarefreePart, hn]
  rw [hdef, h1, ← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_add, Nat.mod_add_div]

lemma squarefreePart_pow_of_odd (n : ℕ) (hn : n ≠ 0) {m : ℕ} (hm : Odd m) :
    natSquarefreePart (n ^ m) = natSquarefreePart n := by
  have hm0 : m ≠ 0 := by obtain ⟨t, rfl⟩ := hm; omega
  have hnm : n ^ m ≠ 0 := pow_ne_zero m hn
  have hdef1 : natSquarefreePart (n ^ m) =
      ∏ p ∈ (n ^ m).primeFactors, p ^ ((n ^ m).factorization p % 2) := by
    unfold natSquarefreePart
    split_ifs with h0
    · exact absurd h0 hnm
    · rfl
  have hdef2 : natSquarefreePart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    unfold natSquarefreePart
    split_ifs with h0
    · exact absurd h0 hn
    · rfl
  rw [hdef1, hdef2, Nat.primeFactors_pow n hm0]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod, Nat.odd_iff.mp hm,
    one_mul, Nat.mod_mod]

lemma signedSquarefreePart_pow_of_odd (b : ℤ) {m : ℕ} (hm : Odd m) :
    signedSquarefreePart (b ^ m) = signedSquarefreePart b := by
  by_cases hb : b = 0
  · subst hb
    have hm0 : m ≠ 0 := by obtain ⟨t, rfl⟩ := hm; omega
    simp [signedSquarefreePart, natSquarefreePart, zero_pow hm0]
  have hb_abs : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hsign : (b ^ m).sign = b.sign := by
    rcases Int.lt_trichotomy b 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, Int.sign_eq_neg_one_of_neg (hm.pow_neg hlt)]
    · exact absurd rfl hb
    · rw [Int.sign_eq_one_of_pos hgt]
      exact Int.sign_eq_one_of_pos (pow_pos hgt m)
  unfold signedSquarefreePart
  rw [hsign, Int.natAbs_pow, squarefreePart_pow_of_odd b.natAbs hb_abs hm]

lemma signedSquarefreePart_spec (b : ℤ) (hb : b ≠ 0) :
    Squarefree (signedSquarefreePart b) ∧
      ∃ s : ℤ, s ≠ 0 ∧ b = signedSquarefreePart b * s ^ 2 := by
  have hb_abs : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  obtain ⟨s, hs0, hs⟩ := nat_sq_mul_squarefreePart b.natAbs hb_abs
  have hsq : Squarefree (signedSquarefreePart b) := by
    rw [← Int.squarefree_natAbs]
    unfold signedSquarefreePart
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hsign : b.sign.natAbs = 1 := by
      rcases Int.lt_trichotomy b 0 with hlt | rfl | hgt
      · simp [Int.sign_eq_neg_one_of_neg hlt]
      · exact absurd rfl hb
      · simp [Int.sign_eq_one_of_pos hgt]
    rw [hsign, one_mul]
    exact squarefree_natSquarefreePart hb_abs
  refine ⟨hsq, (s : ℤ), by exact_mod_cast hs0.ne', ?_⟩
  unfold signedSquarefreePart
  rw [mul_assoc]
  have hmul : (natSquarefreePart b.natAbs : ℤ) * (s : ℤ) ^ 2 = (b.natAbs : ℤ) := by
    exact_mod_cast hs.symm
  rw [hmul, Int.sign_mul_natAbs]

/-- Canonical decomposition of every valid base `a : ℤ` (`¬ IsSquare a ∧ a ≠ -1`). -/
theorem canonical_decomposition {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    ∃ (b b₀ s : ℤ),
      let m := maxOddExponent a
      1 ≤ m ∧ Odd m ∧ a = b ^ m ∧
      (∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u) ∧
      b = b₀ * s ^ 2 ∧
      b₀ = signedSquarefreePart a ∧
      Squarefree b₀ ∧
      s ≠ 0 ∧
      (∃ s' : ℤ, s' ≠ 0 ∧ a = b₀ * s' ^ 2) := by
  have hne' := powerExponents_nonempty hnsq hne
  have hm := Finset.max'_mem (powerExponents a) hne'
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hm).2
  have hb' : b ^ maxOddExponent a = a := by
    simpa [maxOddExponent, hne'] using hb
  clear hb
  rename' hb' => hb
  have hm1 : 1 ≤ maxOddExponent a := maxOddExponent_pos hnsq hne
  have hmodd : Odd (maxOddExponent a) := maxOddExponent_odd hnsq hne
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hb
    exact hnsq ⟨0, by simp [← hb]⟩
  have hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u := by
    intro v u hu hvu
    have hpow : v ^ (u * maxOddExponent a) = a := by
      rw [pow_mul, ← hvu, hb]
    have hle := le_maxOddExponent_of_pow_eq hnsq hne (by nlinarith) hpow
    nlinarith
  obtain ⟨hsq, s, hs0, hbs⟩ := signedSquarefreePart_spec b hb0
  have hb0_eq : signedSquarefreePart b = signedSquarefreePart a := by
    rw [← hb, signedSquarefreePart_pow_of_odd b hmodd]
  have hmodd_ex := hmodd
  obtain ⟨t, ht⟩ := hmodd_ex
  have ha_sq : a = signedSquarefreePart a * (s * b ^ t) ^ 2 := by
    calc a = b ^ (2 * t + 1) := by rw [← hb, ht]
      _ = b * b ^ (2 * t) := pow_succ' b (2 * t)
      _ = (signedSquarefreePart a * s ^ 2) * (b ^ t) ^ 2 := by
        rw [hbs, ← hb0_eq, mul_comm 2 t, pow_mul]
      _ = signedSquarefreePart a * (s * b ^ t) ^ 2 := by ring
  refine ⟨b, signedSquarefreePart a, s, hm1, hmodd, hb.symm, hnp, ?_, rfl, ?_, hs0,
    s * b ^ t, mul_ne_zero hs0 (pow_ne_zero t hb0), ha_sq⟩
  · rw [← hb0_eq]; exact hbs
  · rw [← hb0_eq]; exact hsq

/-- For `a = b ^ m` with `Odd m`, `b` not a nontrivial power, and `¬ IsSquare a`,
no prime `q ∉ m.primeFactors` can satisfy `a = n ^ q`. -/
theorem not_prime_pow_outside {a b : ℤ} {m : ℕ}
    (hnsq : ¬ IsSquare a) (ha : a = b ^ m) (hm1 : 1 ≤ m)
    (hnp : ∀ (v : ℤ) (u : ℕ), 1 < u → b ≠ v ^ u) :
    ∀ q : ℕ, q.Prime → q ∉ m.primeFactors → ∀ n : ℤ, a ≠ n ^ q := by
  intro q hq hex n hnq
  by_cases hq2 : q = 2
  · subst hq2
    exact hnsq ⟨n, by rw [hnq, sq]⟩
  · have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hm0 : m ≠ 0 := by omega
    have hcop : q.Coprime m := hq.coprime_iff_not_dvd.mpr fun hd =>
      hex (Nat.mem_primeFactors.mpr ⟨hq, hd, hm0⟩)
    have hpow : b.natAbs ^ m = n.natAbs ^ q := by
      have := congrArg Int.natAbs (ha.symm.trans hnq)
      simpa only [Int.natAbs_pow] using this
    obtain ⟨v₀, hv₀, -⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hcop.symm hpow
    have hsign_pow : ∀ z : ℤ, (z.sign) ^ q = z.sign := fun z => by
      rcases Int.lt_trichotomy z 0 with hlt | rfl | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt, hqodd.neg_one_pow]
      · simp [hq.ne_zero]
      · rw [Int.sign_eq_one_of_pos hgt, one_pow]
    let v : ℤ := b.sign * (v₀ : ℤ)
    have hvq : v ^ q = b := by
      dsimp [v]
      rw [mul_pow, hsign_pow b, ← Nat.cast_pow, ← hv₀, Int.sign_mul_natAbs]
    exact hnp v q hq.one_lt hvq.symm

/-- Positivity of `powCorrectionFactor m` for odd `m`. -/
theorem powCorrectionFactor_pos {m : ℕ} (hm : Odd m) : 0 < powCorrectionFactor m := by
  unfold powCorrectionFactor
  refine Finset.prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hd : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp'.two_le; omega)
  have hnum : 0 < (p : ℝ) * (p - 2 : ℝ) := mul_pos (by linarith) (by linarith)
  have hden : 0 < (p : ℝ) ^ 2 - p - 1 := by nlinarith
  exact div_pos hnum hden

private lemma prod_abs_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ 1) : |∏ x ∈ s, f x| ≤ 1 := by
  rw [Finset.abs_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hfx := hf x (Finset.mem_insert_self x s)
    have hrem : ∏ y ∈ s, |f y| ≤ 1 := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    calc |f x| * ∏ y ∈ s, |f y|
        ≤ 1 * 1 := mul_le_mul hfx hrem (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
      _ = 1 := one_mul _

/-- Positivity of `entanglementFactor b₀ m` for squarefree `b₀ ≠ 1` and odd `m`. -/
theorem entanglementFactor_pos {b₀ : ℤ} {m : ℕ} (hs : Squarefree b₀)
    (hb1 : b₀ ≠ 1) (hm : Odd m) : 0 < entanglementFactor b₀ m := by
  by_cases h4 : b₀ ≡ 1 [ZMOD 4]
  · rw [entanglementFactor_of_modEq h4]
    have hm0 : m ≠ 0 := by obtain ⟨t, rfl⟩ := hm; omega
    have hb0 : b₀ ≠ 0 := hs.ne_zero
    have h2ndvd : ¬ 2 ∣ b₀.natAbs := by
      intro hd
      have h2z : (2 : ℤ) ∣ b₀ := Int.natCast_dvd.mpr hd
      change b₀ % 4 = 1 % 4 at h4
      omega
    have hprime3 : ∀ p ∈ b₀.natAbs.primeFactors, 3 ≤ p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact h2ndvd (Nat.dvd_of_mem_primeFactors hp)
      have := hp'.two_le
      omega
    let S₁ := (b₀.natAbs.gcd m).primeFactors
    let S₂ := b₀.natAbs.primeFactors \ m.primeFactors
    let P₁ := ∏ p ∈ S₁, 1 / (2 - p : ℝ)
    let P₂ := ∏ p ∈ S₂, 1 / (1 + p - p ^ 2 : ℝ)
    change 0 < 1 - P₁ * P₂
    have hP₁ : |P₁| ≤ 1 := by
      dsimp [P₁]
      refine prod_abs_le_one S₁ _ fun p hp => ?_
      have hpS : p ∈ b₀.natAbs.primeFactors := by
        have h := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr
          ⟨h.1, h.2.1.trans (Nat.gcd_dvd_left _ _), Int.natAbs_ne_zero.mpr hb0⟩
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hprime3 p hpS
      rw [abs_div, abs_one, div_le_one (abs_pos.mpr (by linarith))]
      rw [abs_of_nonpos (by linarith)]
      linarith
    by_cases hne2 : S₂.Nonempty
    · have hP₂ : |P₂| ≤ 1 / 5 := by
        obtain ⟨q, hq⟩ := hne2
        dsimp [P₂]
        rw [← Finset.mul_prod_erase S₂ _ hq, abs_mul]
        have hqS : q ∈ b₀.natAbs.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hprime3 q hqS
        have hqterm : |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| ≤ 1 / 5 := by
          have hneg : 1 + (q : ℝ) - (q : ℝ) ^ 2 ≤ -5 := by nlinarith
          rw [abs_div, abs_one, abs_of_nonpos (by linarith)]
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        have hrest : |∏ p ∈ S₂.erase q, 1 / (1 + p - p ^ 2 : ℝ)| ≤ 1 := by
          refine prod_abs_le_one (S₂.erase q) _ fun p hp => ?_
          have hpS : p ∈ b₀.natAbs.primeFactors :=
            (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2).1
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hprime3 p hpS
          have hneg : 1 + (p : ℝ) - (p : ℝ) ^ 2 ≤ -5 := by nlinarith
          rw [abs_div, abs_one, abs_of_nonpos (by linarith)]
          rw [div_le_one (by linarith)]
          linarith
        calc |1 / (1 + (q : ℝ) - (q : ℝ) ^ 2)| *
              |∏ p ∈ S₂.erase q, 1 / (1 + (p : ℝ) - (p : ℝ) ^ 2)|
            ≤ (1 / 5) * 1 := mul_le_mul hqterm hrest (abs_nonneg _) (by norm_num)
          _ = 1 / 5 := mul_one _
      have hprod : |P₁ * P₂| ≤ 1 / 5 := by
        rw [abs_mul]
        calc |P₁| * |P₂|
            ≤ 1 * (1 / 5) := mul_le_mul hP₁ hP₂ (abs_nonneg _) zero_le_one
          _ = 1 / 5 := one_mul _
      linarith [(abs_le.mp hprod).2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne2
      have hP₂ : P₂ = 1 := by simp [P₂, hne2]
      by_cases hbig : ∃ q ∈ S₁, 5 ≤ q
      · obtain ⟨q, hq, hq5⟩ := hbig
        have hP₁_lt : |P₁| ≤ 1 / 3 := by
          dsimp [P₁]
          rw [← Finset.mul_prod_erase S₁ _ hq, abs_mul]
          have hq5r : (5 : ℝ) ≤ q := by exact_mod_cast hq5
          have hqterm : |1 / (2 - (q : ℝ))| ≤ 1 / 3 := by
            rw [abs_div, abs_one, abs_of_nonpos (by linarith)]
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          have hrest : |∏ p ∈ S₁.erase q, 1 / (2 - p : ℝ)| ≤ 1 := by
            refine prod_abs_le_one (S₁.erase q) _ fun p hp => ?_
            have hpS : p ∈ b₀.natAbs.primeFactors := by
              have h := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
              exact Nat.mem_primeFactors.mpr
                ⟨h.1, h.2.1.trans (Nat.gcd_dvd_left _ _), Int.natAbs_ne_zero.mpr hb0⟩
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hprime3 p hpS
            rw [abs_div, abs_one, abs_of_nonpos (by linarith)]
            rw [div_le_one (by linarith)]
            linarith
          calc |1 / (2 - (q : ℝ))| * |∏ p ∈ S₁.erase q, 1 / (2 - (p : ℝ))|
              ≤ (1 / 3) * 1 := mul_le_mul hqterm hrest (abs_nonneg _) (by norm_num)
            _ = 1 / 3 := mul_one _
        rw [hP₂, mul_one]
        linarith [(abs_le.mp hP₁_lt).2]
      · push Not at hbig
        have hsub : b₀.natAbs.primeFactors ⊆ {3} := by
          intro q hq
          have hq_m : q ∈ m.primeFactors := by
            by_contra hnm
            have : q ∈ S₂ := Finset.mem_sdiff.mpr ⟨hq, hnm⟩
            simp [hne2] at this
          have hqS₁ : q ∈ S₁ := Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hq,
              Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq_m),
              Nat.gcd_ne_zero_right hm0⟩
          have hq3 := hprime3 q hq
          have hq5 := hbig q hqS₁
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqeq : q = 3 := by
            by_contra hne3
            have hq4 : q = 4 := by omega
            subst hq4
            exact absurd hqp (by decide)
          simp [hqeq]
        have hsq_abs : Squarefree b₀.natAbs := Int.squarefree_natAbs.mpr hs
        have hprod_eq : b₀.natAbs = ∏ p ∈ b₀.natAbs.primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree hsq_abs).symm
        rcases Finset.subset_singleton_iff.mp hsub with hempty | h3
        · have habs1 : b₀.natAbs = 1 := by rw [hprod_eq, hempty, Finset.prod_empty]
          change b₀ % 4 = 1 % 4 at h4
          omega
        · have habs3 : b₀.natAbs = 3 := by rw [hprod_eq, h3, Finset.prod_singleton]
          have h3m : 3 ∣ m := by
            have h3mem : 3 ∈ b₀.natAbs.primeFactors := by rw [h3]; simp
            by_contra hnm
            have : 3 ∈ S₂ := Finset.mem_sdiff.mpr ⟨h3mem, by
              intro hm3; exact hnm (Nat.dvd_of_mem_primeFactors hm3)⟩
            simp [hne2] at this
          have hS₁ : S₁ = {3} := by
            have hgcd : b₀.natAbs.gcd m = 3 := by
              rw [habs3]
              exact Nat.gcd_eq_left h3m
            have h3pf : (3 : ℕ).primeFactors = {3} := by
              ext p
              rw [Nat.mem_primeFactors, Finset.mem_singleton]
              constructor
              · rintro ⟨hp, hd, _⟩
                exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one
              · rintro rfl
                exact ⟨Nat.prime_three, dvd_rfl, by norm_num⟩
            simp [S₁, hgcd, h3pf]
          have hP₁val : P₁ = -1 := by
            dsimp [P₁]
            rw [hS₁, Finset.prod_singleton]
            norm_num
          rw [hP₁val, hP₂]
          norm_num
  · rw [entanglementFactor_of_not_modEq h4]
    exact zero_lt_one

/-- For every `a : ℤ`, `0 < artinDensity a` if and only if `¬ IsSquare a ∧ a ≠ -1`. -/
theorem artinDensity_pos {a : ℤ} (hnsq : ¬ IsSquare a) (hne : a ≠ -1) :
    0 < artinDensity a := by
  have hdef : artinDensity a =
      ArtinConstant * powCorrectionFactor (maxOddExponent a) *
        entanglementFactor (signedSquarefreePart a) (maxOddExponent a) := by
    simp [artinDensity, hnsq, hne]
  rw [hdef]
  obtain ⟨b, b₀, s, _, hmodd, _, _, _, hb₀eq, hsq, _, s', _, ha_sq⟩ :=
    canonical_decomposition hnsq hne
  have hb₀1 : b₀ ≠ 1 := by
    rintro rfl
    exact hnsq ⟨s', by rw [ha_sq, one_mul, sq]⟩
  rw [← hb₀eq]
  exact mul_pos (mul_pos ArtinTwo.artinConstant_pos (powCorrectionFactor_pos hmodd))
    (entanglementFactor_pos hsq hb₀1 hmodd)

theorem artinDensity_pos_iff (a : ℤ) :
    0 < artinDensity a ↔ ¬ IsSquare a ∧ a ≠ -1 := by
  constructor
  · intro h
    by_contra hc
    have hc' : IsSquare a ∨ a = -1 := by tauto
    have h0 : artinDensity a = 0 := by simp [artinDensity, hc']
    linarith
  · rintro ⟨h1, h2⟩
    exact artinDensity_pos h1 h2

end ArtinAllBases
