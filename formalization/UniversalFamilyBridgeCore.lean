/-!
Kernel-checked logical bridge underlying Hooley's hypothesis.

`K k` is instantiated in the application by the splitting field of
`X^k - 2`; `squarefree` by `Nat.Squarefree`; `isNumberField` by the
`NumberField` typeclass predicate; and `ERH` by the Dedekind-zeta ERH
definition shared (up to namespace) by the two upstream formalizations.
-/

universe u

def HooleyHypothesisForFamily
    (K : ℕ → Type u)
    (squarefree : ℕ → Prop)
    (isNumberField : Type u → Prop)
    (ERH : Type u → Prop) : Prop :=
  ∀ k, squarefree k → isNumberField (K k) → ERH (K k)

theorem universal_ERH_implies_HooleyHypothesisForFamily
    (K : ℕ → Type u)
    (squarefree : ℕ → Prop)
    (isNumberField : Type u → Prop)
    (ERH : Type u → Prop)
    (hUniversal : ∀ F, isNumberField F → ERH F) :
    HooleyHypothesisForFamily K squarefree isNumberField ERH := by
  intro k hk hK
  exact hUniversal (K k) hK

theorem Hooley_conclusion_of_universal_ERH
    (K : ℕ → Type u)
    (squarefree : ℕ → Prop)
    (isNumberField : Type u → Prop)
    (ERH : Type u → Prop)
    (Conclusion : Prop)
    (hUniversal : ∀ F, isNumberField F → ERH F)
    (hHooley : HooleyHypothesisForFamily K squarefree isNumberField ERH → Conclusion) :
    Conclusion := by
  exact hHooley (universal_ERH_implies_HooleyHypothesisForFamily
    K squarefree isNumberField ERH hUniversal)

#print axioms universal_ERH_implies_HooleyHypothesisForFamily
#print axioms Hooley_conclusion_of_universal_ERH
