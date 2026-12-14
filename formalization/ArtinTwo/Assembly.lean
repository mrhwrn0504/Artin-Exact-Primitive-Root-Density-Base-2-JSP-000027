module
public import ArtinTwo.Reduction
public import ArtinTwo.Counting

/-! Explicit end statement, parameterized by the four inputs still being built. -/
open Filter Asymptotics ArtinPrimitiveRootsConjecture
open OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1
open scoped Topology

public section
namespace ArtinTwo

theorem explicit_from_inputs (finiteDensity : H1) (tail : H2)
    (erh : ∀ (K : Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K)
    (pnt : Tendsto (fun x : ℝ => ((Nat.primesBelow ⌈x⌉₊).card : ℝ) *
        (Real.log x / x)) atTop (𝓝 1)) :
    (fun x : ℝ => (((Nat.primesLE ⌊x⌋₊).filter
      (fun p => orderOf (2 : ZMod p) = p - 1)).card : ℝ)) ~[atTop]
    (fun x : ℝ => (∏' q : Nat.Primes, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) *
      ∫ t in (2 : ℝ)..x, 1 / Real.log t) := by
  have hh : HooleyHypothesis 2 := by
    intro k _
    let K := (Polynomial.X ^ k - Polynomial.C ((2 : ℤ) : ℚ)).SplittingField
    let := NumberField.of_module_finite ℚ K
    exact erh K
  have hd := OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.main
    finiteDensity tail 2 2 1 (by norm_num) two_not_power two_squarefree two_mod_four hh
  change (fun x : ℝ => (N₂ x : ℝ)) ~[atTop] (fun x => ArtinConstant * Li x)
  exact isEquivalent_of_tendsto_one (ratio_from_density hd pnt)

end ArtinTwo
#print axioms ArtinTwo.explicit_from_inputs
