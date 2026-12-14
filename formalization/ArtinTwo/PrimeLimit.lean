module
public import ArtinTwo.Finite
public section

/-! Obtain the real-variable prime number theorem from the splitting
theorem for the polynomial X. No additional analytic axiom is used. -/

open Filter Polynomial Elliott
open scoped Topology Classical

namespace ArtinTwo

theorem pnt_strict : Tendsto
    (fun x : ℝ => ((Nat.primesBelow ⌈x⌉₊).card : ℝ) * (Real.log x / x)) atTop (𝓝 1) := by
  have : IsSplittingField ℚ ℚ (X : ℚ[X]) := ⟨by simp, Subsingleton.elim _ _⟩
  have hdegree : splittingDegree (X : ℚ[X]) = 1 := by
    rw [splittingDegree, ← (IsSplittingField.algEquiv ℚ (X : ℚ[X])).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have hall : Tendsto (fun x : ℝ => primeCount (fun _ => True) x * (Real.log x / x))
      atTop (𝓝 1) := by
    simpa only [Polynomial.map_X, Splits.X, hdegree, Nat.cast_one, div_one]
      using polynomialSplittingDensity_proved X monic_X
  simpa [primeCount] using hall

end ArtinTwo

#print axioms ArtinTwo.pnt_strict
