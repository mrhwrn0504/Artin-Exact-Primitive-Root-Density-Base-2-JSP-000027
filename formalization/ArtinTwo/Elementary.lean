module
public import ArtinTwo.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Int.ModEq
public section

/-! Arithmetic input for the base-two case and nonvanishing of the constant. -/

open ArtinPrimitiveRootsConjecture
namespace ArtinTwo

theorem two_not_power (n : ℤ) (m : ℕ) (hm : m ≠ 1) : (2 : ℤ) ≠ n ^ m := by
  intro h
  have hn : n.natAbs ^ m = 2 := by
    simpa using congrArg Int.natAbs h.symm
  exact hm (Nat.prime_two.pow_eq_iff.mp hn).2

theorem two_squarefree : Squarefree (2 : ℤ) := Int.prime_two.squarefree

theorem two_mod_four : ¬ (2 : ℤ) ≡ 1 [ZMOD 4] := by decide

/-- The factors lie in (0,1) and the sum of their deficits converges. -/
theorem artinConstant_pos : 0 < ArtinConstant := by
  let w (q : Nat.Primes) := 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))
  have sq : Summable (fun q : Nat.Primes => ((q.val : ℝ)^2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Subtype.val_injective
  have sw : Summable w := by
    apply (sq.mul_left 2).of_norm_bounded
    intro q
    have two : (2 : ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
    have pos : 0 < (q.val : ℝ) := by linarith
    have sub : 0 < (q.val : ℝ)-1 := by linarith
    simp only [w, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg pos.le sub.le)),
      ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (mul_pos pos sub) (pow_pos pos 2)]
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr two)]
  have hpos : ∀ q, 0 < 1 + (-w) q := by
    intro q
    have hq : (2 : ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
    have hgt : (1 : ℝ) < (q.val : ℝ) * (q.val - 1 : ℝ) := by nlinarith
    rw [Pi.neg_apply, ← sub_eq_add_neg]
    exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (q.val : ℝ) * (q.val - 1 : ℝ))).mpr hgt)
  have ht := Real.rexp_tsum_eq_tprod hpos (Real.summable_log_one_add_of_summable sw.neg)
  have hp := (Real.exp_pos _).trans_eq ht
  simpa only [ArtinConstant, w, Pi.neg_apply, sub_eq_add_neg] using hp

end ArtinTwo

#print axioms ArtinTwo.two_not_power
#print axioms ArtinTwo.artinConstant_pos
