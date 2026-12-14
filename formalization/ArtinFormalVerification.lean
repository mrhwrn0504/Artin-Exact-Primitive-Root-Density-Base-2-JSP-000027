module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
Formal bridge for the ERH hypothesis used in Hooley's Artin theorem.

The definitions below mirror the published definitions in
`FormalConjectures/Millennium/RiemannHypothesis.lean` and
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`.
The purpose of this file is to kernel-check the specialization from universal
Dedekind-zeta ERH to the entire squarefree Kummer splitting-field family.
-/

namespace ArtinFormalVerification

namespace ERH

def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧
    ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

open Polynomial

def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    let K := (X ^ k - C (a : ℚ)).SplittingField
    letI := NumberField.of_module_finite ℚ K
    ERH.ExtendedRiemannHypothesis K

theorem universal_erh_implies_hooley_hypothesis
    (hUniversal : ∀ (K : Type) [Field K] [NumberField K],
      ERH.ExtendedRiemannHypothesis K)
    (a : ℤ) : HooleyHypothesis a := by
  intro k _
  let K := (X ^ k - C (a : ℚ)).SplittingField
  let := NumberField.of_module_finite ℚ K
  exact hUniversal K

theorem universal_erh_implies_hooley_hypothesis_two
    (hUniversal : ∀ (K : Type) [Field K] [NumberField K],
      ERH.ExtendedRiemannHypothesis K) :
    HooleyHypothesis 2 :=
  universal_erh_implies_hooley_hypothesis hUniversal 2

end ArtinFormalVerification

#print axioms ArtinFormalVerification.universal_erh_implies_hooley_hypothesis_two
