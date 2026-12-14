module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-! The offset logarithmic integral and its first asymptotic term. -/

open Filter Real Asymptotics MeasureTheory
open scoped Topology

namespace ArtinTwo
noncomputable section

/-- The convention used here is Li(x) = ∫₂ˣ dt / log t. -/
def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / log t

theorem log_div_self : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem li_eval {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in (2 : ℝ)..x, 1 / log t ^ 2 := by
  have hsub : ∀ t ∈ Set.uIcc (2 : ℝ) x, 1 < t := by
    rw [Set.uIcc_of_le hx]
    exact fun _ ht => lt_of_lt_of_le (by norm_num) ht.1
  have h₁ : IntervalIntegrable (fun t : ℝ => 1 / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' := hsub t ht
    exact (continuousAt_const.div (continuousAt_log (by linarith))
      (log_pos ht').ne').continuousWithinAt
  have h₂ := Chebyshev.intervalIntegrable_one_div_log_sq
    (by norm_num : (1 : ℝ) < 2) (show 1 < x by linarith)
  have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => u / log u) (1 / log t - 1 / log t ^ 2) t := by
    intro t ht
    have ht' := hsub t ht
    have ht₀ : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (log_pos ht').ne'
    convert (hasDerivAt_id' t).div (Real.hasDerivAt_log ht₀) hl using 1
    field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂] at hi
  exact sub_eq_iff_eq_add.mp hi

/-- A normalization chosen to agree with the finite-density engine. -/
theorem li_scaled : Tendsto (fun x : ℝ => Li x * (log x / x)) atTop (𝓝 1) := by
  have hr : (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / log t ^ 2) =o[atTop]
      (fun x => x / log x) := by
    refine Chebyshev.integral_one_div_log_sq_isBigO.trans_isLittleO ?_
    refine (isLittleO_iff_tendsto' (by simp)).mpr ?_
    refine Tendsto.congr' (f₁ := fun x : ℝ => (log x)⁻¹) ?_
      tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hl := (log_pos hx).ne'
    have hx' : x ≠ 0 := by linarith
    field_simp
  have h := ((tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))).sub
    (log_div_self.const_mul (2 / log 2))).add hr.tendsto_div_nhds_zero
  rw [mul_zero, sub_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hl : log x ≠ 0 := (log_pos (show 1 < x by linarith)).ne'
  have hx' : x ≠ 0 := by linarith
  rw [li_eval hx]
  field_simp

theorem li_equivalent : Li ~[atTop] (fun x : ℝ => x / log x) := by
  apply isEquivalent_of_tendsto_one
  refine li_scaled.congr fun x => ?_
  change Li x * (log x / x) = Li x / (x / log x)
  rw [div_eq_mul_inv (Li x), inv_div]

end
end ArtinTwo

#print axioms ArtinTwo.li_equivalent
