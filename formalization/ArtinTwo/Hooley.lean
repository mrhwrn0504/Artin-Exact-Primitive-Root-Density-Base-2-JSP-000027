module
public import ArtinTwo.Finite
public import ArtinTwo.Tail
public import ArtinTwo.Elementary
public section

/-! Combine the two independently proved inputs of the finite-sieve reduction. -/
open ArtinPrimitiveRootsConjecture

namespace ArtinTwo

theorem conditional_hooley (a a₀ b : ℤ) (ha : a = a₀ * b ^ 2)
    (hn : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m)
    (hs : Squarefree a₀) (hd : ¬ a₀ ≡ 1 [ZMOD 4]) (h : HooleyHypothesis a) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.main
    OMA.artinH1 OMA.artinH2 a a₀ b ha hn hs hd h

theorem conditional_two (h : HooleyHypothesis 2) :
    (S 2).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_hooley 2 2 1 (by norm_num) two_not_power two_squarefree two_mod_four h

end ArtinTwo

#print axioms OMA.artinH1
#print axioms OMA.artinH2
#print axioms ArtinTwo.conditional_two
