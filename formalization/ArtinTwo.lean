import ArtinTwo.FromERH
import ArtinTwo.Hooley
import ArtinTwo.PrimeLimit
import ArtinTwo.Assembly

/-! Artin's exact density for base 2. All hypotheses are discharged here. -/

open Filter Asymptotics ArtinPrimitiveRootsConjecture
open scoped Topology

namespace ArtinTwo

/-- Relative density among primes. -/
theorem density_two : (S 2).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_two (hooley_hypothesis 2)

/-- Ratio form, with the inclusive count and the integral starting at 2. -/
theorem ratio_two :
    Tendsto (fun x : ℝ => (N₂ x : ℝ) / (ArtinConstant * Li x)) atTop (𝓝 1) :=
  ratio_from_density density_two pnt_strict

/-- Exact asymptotic for the count of primes at which 2 is a primitive root. -/
theorem artin_two :
    (fun x : ℝ => (N₂ x : ℝ)) ~[atTop] (fun x => ArtinConstant * Li x) :=
  isEquivalent_of_tendsto_one ratio_two

/-- Explicit version for checking the statement without any local definitions. -/
theorem artin_two_explicit :
    (fun x : ℝ => (((Nat.primesLE ⌊x⌋₊).filter
      (fun p => orderOf (2 : ZMod p) = p - 1)).card : ℝ)) ~[atTop]
    (fun x : ℝ => (∏' q : Nat.Primes, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) *
      ∫ t in (2 : ℝ)..x, 1 / Real.log t) :=
  explicit_from_inputs OMA.artinH1 OMA.artinH2
    (fun K _ _ => (erh_agrees K).mpr
      (OAI.NumberTheory.ERH.extended_riemann_hypothesis K)) pnt_strict

end ArtinTwo

#check ArtinTwo.artin_two_explicit
#print axioms ArtinTwo.density_two
#print axioms ArtinTwo.ratio_two
#print axioms ArtinTwo.artin_two
#print axioms ArtinTwo.artin_two_explicit
