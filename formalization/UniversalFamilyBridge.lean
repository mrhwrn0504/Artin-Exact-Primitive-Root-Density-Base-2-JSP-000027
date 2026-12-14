import Mathlib.NumberTheory.NumberField.Basic

/-!
This is the type-level bridge used by Hooley's hypothesis: a theorem for every
number field immediately gives the same theorem for any indexed family of
number fields, restricted to any chosen index predicate (in the application,
the squarefree indices of the Kummer splitting fields).

The predicate `ERH` is intentionally an argument so this lemma does not
redefine the analytic ERH notion from either upstream project.
-/

universe u v

theorem universal_numberfield_theorem_to_indexed_family
    {ι : Type v} (K : ι → Type u)
    (hField : ∀ i, Field (K i))
    (hNumberField : ∀ i, NumberField (K i))
    (P : ι → Prop) (ERH : Type u → Prop)
    (hUniversal : ∀ (F : Type u) [Field F] [NumberField F], ERH F) :
    ∀ i, P i → ERH (K i) := by
  intro i _
  letI : Field (K i) := hField i
  letI : NumberField (K i) := hNumberField i
  exact hUniversal (K i)
