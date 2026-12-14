import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import ArtinTwo.Definitions

/-! Specialize the proved universal theorem to each splitting field.
The source and target predicates are definitionally equal. -/

open Polynomial ArtinPrimitiveRootsConjecture

namespace ArtinTwo

theorem erh_agrees (K : Type*) [Field K] [NumberField K] :
    ERH.ExtendedRiemannHypothesis K ↔
      OAI.NumberTheory.ERH.ExtendedRiemannHypothesis K := Iff.rfl

theorem hooley_hypothesis (a : ℤ) : HooleyHypothesis a := by
  intro k _
  let K := (X ^ k - C (a : ℚ)).SplittingField
  letI := NumberField.of_module_finite ℚ K
  exact (erh_agrees K).mpr (OAI.NumberTheory.ERH.extended_riemann_hypothesis K)

end ArtinTwo

#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms ArtinTwo.hooley_hypothesis
