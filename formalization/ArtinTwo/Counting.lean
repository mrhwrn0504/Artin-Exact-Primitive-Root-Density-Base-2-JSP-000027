module
public import ArtinTwo.Elementary
public import ArtinTwo.LogIntegral
@[expose] public section

/-! The strict endpoint in the splitting count, the inclusive prime count,
and the real-variable asymptotic in the question. -/

open Filter Real Asymptotics ArtinPrimitiveRootsConjecture
open scoped Topology Classical

namespace ArtinTwo
noncomputable section

/-- Number of primes p ≤ x for which the multiplicative order of 2 is p − 1. -/
def N₂ (x : ℝ) : ℕ :=
  ((Nat.primesLE ⌊x⌋₊).filter (fun p => orderOf (2 : ZMod p) = p - 1)).card

theorem mem_counted {x : ℝ} {p : ℕ} :
    p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => orderOf (2 : ZMod p) = p - 1) ↔
      p.Prime ∧ (p : ℝ) ≤ x ∧ orderOf (2 : ZMod p) = p - 1 := by
  rw [Finset.mem_filter, Nat.mem_primesLE]
  by_cases hp : p.Prime
  · rw [Nat.le_floor_iff' hp.ne_zero]
    tauto
  · simp [hp]

theorem endpoint_gap (x : ℝ) :
    (Nat.primesBelow ⌈x⌉₊).card ≤ (Nat.primesLE ⌊x⌋₊).card ∧
    (Nat.primesLE ⌊x⌋₊).card ≤ (Nat.primesBelow ⌈x⌉₊).card + 1 := by
  refine ⟨Finset.card_le_card (Nat.primesBelow_mono (Nat.ceil_le_floor_add_one x)), ?_⟩
  refine (Finset.card_le_card (Nat.primesLE_mono (Nat.floor_le_ceil x))).trans ?_
  rw [Nat.primesLE, Nat.primesBelow_succ]
  split
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

theorem inclusive_prime_limit
    (h : Tendsto (fun x : ℝ => ((Nat.primesBelow ⌈x⌉₊).card : ℝ) * (log x / x))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => ((Nat.primesLE ⌊x⌋₊).card : ℝ) * (log x / x)) atTop (𝓝 1) := by
  have hu := h.add log_div_self
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : 0 < log x := log_pos hx
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (endpoint_gap x).1)
      (div_nonneg hp.le (by linarith))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : 0 < log x := log_pos hx
    have hc : ((Nat.primesLE ⌊x⌋₊).card : ℝ) ≤ ((Nat.primesBelow ⌈x⌉₊).card : ℝ) + 1 := by
      exact_mod_cast (endpoint_gap x).2
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right hc (div_nonneg hp.le (show 0 ≤ x by linarith))

theorem two_relative_limit (h : (S 2).HasDensity ArtinConstant {p | p.Prime}) :
    Tendsto (fun x : ℝ => (N₂ x : ℝ) / (Nat.primesLE ⌊x⌋₊).card) atTop (𝓝 ArtinConstant) := by
  have ht : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  unfold Set.HasDensity at h
  refine (h.comp ht).congr fun x => ?_
  have hd : ({p : ℕ | p.Prime} ∩ Set.Iio (⌊x⌋₊ + 1)) = (Nat.primesLE ⌊x⌋₊ : Set ℕ) := by
    ext p
    simp [Nat.mem_primesLE, and_comm]
  have hn : ((S 2 ∩ {p : ℕ | p.Prime}) ∩ Set.Iio (⌊x⌋₊ + 1)) =
      (((Nat.primesLE ⌊x⌋₊).filter (fun p => orderOf (2 : ZMod p) = p - 1)) : Set ℕ) := by
    ext p
    simp [S, Nat.mem_primesLE]
    tauto
  change (S 2).partialDensity {p | p.Prime} (⌊x⌋₊ + 1) = _
  rw [Set.partialDensity, hn, hd, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rfl

theorem scaled_from_density
    (h : (S 2).HasDensity ArtinConstant {p | p.Prime})
    (hp : Tendsto (fun x : ℝ => ((Nat.primesBelow ⌈x⌉₊).card : ℝ) * (log x / x))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (N₂ x : ℝ) * (log x / x)) atTop (𝓝 ArtinConstant) := by
  have ht := (two_relative_limit h).mul (inclusive_prime_limit hp)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h2 : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr (by simpa using hx),
      Nat.prime_two⟩
  have hn : ((Nat.primesLE ⌊x⌋₊).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨2, h2⟩).ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hn]

theorem ratio_from_density
    (h : (S 2).HasDensity ArtinConstant {p | p.Prime})
    (hp : Tendsto (fun x : ℝ => ((Nat.primesBelow ⌈x⌉₊).card : ℝ) * (log x / x))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => (N₂ x : ℝ) / (ArtinConstant * Li x)) atTop (𝓝 1) := by
  have hA := artinConstant_pos.ne'
  have ht := (scaled_from_density h hp).div (li_scaled.const_mul ArtinConstant)
    (by simpa only [mul_one] using hA)
  rw [mul_one, div_self hA] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : log x / x ≠ 0 := div_ne_zero (log_pos hx).ne' (by linarith)
  simp only [Pi.div_apply]
  rw [← mul_assoc ArtinConstant, mul_div_mul_right _ _ hn]

end
end ArtinTwo

#print axioms ArtinTwo.ratio_from_density
