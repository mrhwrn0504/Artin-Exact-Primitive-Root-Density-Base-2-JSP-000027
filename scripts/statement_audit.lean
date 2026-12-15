import ArtinFormalVerification
import ArtinTwo.FromERH
import ArtinTwo
import ArtinAllBases
import ArtinAllBases.Examples

/-!
Standalone statement, semantic bridge, and axiom dependency audit for JSP-000027.
Run from `formalization/` via: `lake env lean ../scripts/statement_audit.lean`
-/

set_option pp.all true in
#check @ArtinAllBases.artin_all_valid_bases

set_option pp.all true in
#check @ArtinAllBases.artin_all_integers

set_option pp.all true in
#check @ArtinAllBases.artin_infinite_iff

set_option pp.all true in
#check @ArtinTwo.artin_two_explicit

set_option pp.all true in
#check @OAI.NumberTheory.ERH.extended_riemann_hypothesis

/-- Minimal intended statement bridge for all integer bases using pure Mathlib primitives. -/
example :
    ∀ a : ℤ, ¬ IsSquare a → a ≠ -1 →
      {p : ℕ | p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1)}.Infinite := by
  intro a hnsq hne
  have hset : ArtinPrimitiveRootsConjecture.S a =
      {p : ℕ | p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1)} :=
    Set.ext (ArtinAllBases.mem_S_iff_isPrimitiveRoot a)
  exact hset ▸ ArtinAllBases.artin_infinite_of_valid a hnsq hne

example :
    ∀ a : ℤ,
      {p : ℕ | p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1)}.Infinite ↔
        ¬ IsSquare a ∧ a ≠ -1 := by
  intro a
  have hset : ArtinPrimitiveRootsConjecture.S a =
      {p : ℕ | p.Prime ∧ IsPrimitiveRoot (a : ZMod p) (p - 1)} :=
    Set.ext (ArtinAllBases.mem_S_iff_isPrimitiveRoot a)
  exact hset ▸ ArtinAllBases.artin_infinite_iff a

#print axioms ArtinFormalVerification.universal_erh_implies_hooley_hypothesis_two
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms ArtinTwo.hooley_hypothesis
#print axioms ArtinTwo.artin_two_explicit
#print axioms ArtinAllBases.artin_all_valid_bases
#print axioms ArtinAllBases.artin_all_integers
#print axioms ArtinAllBases.artin_all_valid_bases_explicit
#print axioms ArtinAllBases.artin_infinite_of_valid
#print axioms ArtinAllBases.artin_infinite_iff
#print axioms ArtinAllBases.artin_exists_ge_primitive_root
#print axioms ArtinAllBases.Examples.density_base_2
#print axioms ArtinAllBases.Examples.density_base_neg_3
#print axioms ArtinAllBases.Examples.density_base_neg_8
#print axioms ArtinAllBases.Examples.density_base_125
#print axioms ArtinAllBases.Examples.density_base_neg_27
#print axioms ArtinAllBases.Examples.density_base_neg_1
