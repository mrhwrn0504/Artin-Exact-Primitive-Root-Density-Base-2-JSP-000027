import ArtinTwo.Counting
import ArtinTwo.LogIntegral
import ArtinTwo.PrimeLimit
import ArtinAllBases.Definitions

/-!
# Density-to-Count Conversion for Arbitrary Bases

Generalizes `ArtinTwo.Counting` from `2` to any integer `a : ℤ` and any
positive limiting density `d > 0`:
`(S a).HasDensity d {p | p.Prime}` implies
`(fun x : ℝ => (N a x : ℝ)) ~[atTop] (fun x => d * Li x)`.
-/

open Filter Real Asymptotics ArtinPrimitiveRootsConjecture
open scoped Topology Classical

namespace ArtinAllBases

theorem relative_limit_of_hasDensity {a : ℤ} {d : ℝ}
    (h : (S a).HasDensity d {p | p.Prime}) :
    Tendsto (fun x : ℝ => (N a x : ℝ) / (Nat.primesLE ⌊x⌋₊).card) atTop (𝓝 d) := by
  have ht : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  unfold Set.HasDensity at h
  refine (h.comp ht).congr fun x => ?_
  have hd : ({p : ℕ | p.Prime} ∩ Set.Iio (⌊x⌋₊ + 1)) = (Nat.primesLE ⌊x⌋₊ : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
      Finset.mem_coe, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hlt⟩ => ⟨Nat.lt_succ_iff.mp hlt, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, Nat.lt_succ_iff.mpr hle⟩⟩
  have hn : ((S a ∩ {p : ℕ | p.Prime}) ∩ Set.Iio (⌊x⌋₊ + 1)) =
      (((Nat.primesLE ⌊x⌋₊).filter (fun p => orderOf (a : ZMod p) = p - 1)) : Set ℕ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_filter, Nat.mem_primesLE]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨hp, hord⟩, _⟩, hlt⟩
      exact ⟨⟨Nat.lt_succ_iff.mp hlt, hp⟩, hord⟩
    · rintro ⟨⟨hle, hp⟩, hord⟩
      exact ⟨⟨⟨hp, hord⟩, hp⟩, Nat.lt_succ_iff.mpr hle⟩
  change (S a).partialDensity {p | p.Prime} (⌊x⌋₊ + 1) = _
  rw [Set.partialDensity, hn, hd, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rfl

theorem scaled_from_density_general {a : ℤ} {d : ℝ}
    (h : (S a).HasDensity d {p | p.Prime}) :
    Tendsto (fun x : ℝ => (N a x : ℝ) * (log x / x)) atTop (𝓝 d) := by
  have ht := (relative_limit_of_hasDensity h).mul (ArtinTwo.inclusive_prime_limit ArtinTwo.pnt_strict)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have h2 : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr (by simpa using hx),
      Nat.prime_two⟩
  have hn : ((Nat.primesLE ⌊x⌋₊).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨2, h2⟩).ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hn]

theorem ratio_from_density_general {a : ℤ} {d : ℝ} (hd : 0 < d)
    (h : (S a).HasDensity d {p | p.Prime}) :
    Tendsto (fun x : ℝ => (N a x : ℝ) / (d * ArtinTwo.Li x)) atTop (𝓝 1) := by
  have hne : d ≠ 0 := hd.ne'
  have ht := (scaled_from_density_general h).div (ArtinTwo.li_scaled.const_mul d)
    (by simpa only [mul_one] using hne)
  rw [mul_one, div_self hne] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : log x / x ≠ 0 := div_ne_zero (log_pos hx).ne' (by linarith)
  simp only [Pi.div_apply]
  rw [← mul_assoc d, mul_div_mul_right _ _ hn]

theorem asymptotic_from_density_general {a : ℤ} {d : ℝ} (hd : 0 < d)
    (h : (S a).HasDensity d {p | p.Prime}) :
    (fun x : ℝ => (N a x : ℝ)) ~[atTop] (fun x => d * ArtinTwo.Li x) :=
  isEquivalent_of_tendsto_one (ratio_from_density_general hd h)

end ArtinAllBases
