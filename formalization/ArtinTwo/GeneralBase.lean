import ArtinTwo.FromERH
import ArtinTwo.Hooley

/-!
# The generic Artin-constant range

The ERH-to-Hooley bridge is already uniform in the integer base.  This module
records the resulting unconditional density theorem for the range where the
generic Artin constant applies: the base is not a nontrivial integral power,
and its squarefree part is not congruent to `1` modulo `4`.

The remaining admissible bases require the power and discriminant correction
cases; this theorem does not claim to cover them.
-/

open ArtinPrimitiveRootsConjecture

namespace ArtinTwo

theorem density_of_generic_base (a a₀ b : ℤ)
    (ha : a = a₀ * b ^ 2)
    (hn : ∀ (n : ℤ) (m : ℕ), m ≠ 1 → a ≠ n ^ m)
    (hs : Squarefree a₀) (hd : ¬ a₀ ≡ 1 [ZMOD 4]) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_hooley a a₀ b ha hn hs hd (hooley_hypothesis a)

end ArtinTwo
