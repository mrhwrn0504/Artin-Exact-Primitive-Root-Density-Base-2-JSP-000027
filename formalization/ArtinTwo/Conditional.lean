module
public import ArtinTwo.Hooley
public import ArtinTwo.PrimeLimit
public import ArtinTwo.Counting

public section
open Filter Asymptotics ArtinPrimitiveRootsConjecture
open scoped Topology

namespace ArtinTwo

/-- This checkpoint needs only the squarefree Kummer fields for base 2. -/
theorem ratio_of_hooley (h : HooleyHypothesis 2) :
    Tendsto (fun x : ℝ => (N₂ x : ℝ) / (ArtinConstant * Li x)) atTop (𝓝 1) :=
  ratio_from_density (conditional_two h) pnt_strict

theorem explicit_of_hooley (h : HooleyHypothesis 2) :
    (fun x : ℝ => (((Nat.primesLE ⌊x⌋₊).filter
      (fun p => orderOf (2 : ZMod p) = p - 1)).card : ℝ)) ~[atTop]
    (fun x : ℝ => (∏' q : Nat.Primes, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) *
      ∫ t in (2 : ℝ)..x, 1 / Real.log t) := by
  change (fun x : ℝ => (N₂ x : ℝ)) ~[atTop] (fun x => ArtinConstant * Li x)
  exact isEquivalent_of_tendsto_one (ratio_of_hooley h)

end ArtinTwo

#print axioms ArtinTwo.ratio_of_hooley
#print axioms ArtinTwo.explicit_of_hooley
