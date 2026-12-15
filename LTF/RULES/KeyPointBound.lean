import LTF.RULES.KeyUnique
import LTF.RULES.PartialBound

/-! A uniform key bound for an actual source-pair prefix.
Both the formula code and its assignment are included in the input.
The bound is chosen before a mask or candidate truth table. -/
namespace LTF.RULES.Key
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]

private def Point (input output : M) :=
  ∃ c e, input = pair c e ∧ Graph (num 0) e c output

private theorem pointDefined : Definable₂ (Point (M := M)) := by
  unfold Definable₂ Point
  repeat' first
    | apply app₄ defGraph
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_eq
    | apply dp_and
    | apply dp_ex

private theorem pointUnique {input left right : M}
    (first : Point input left) (second : Point input right) : left = right := by
  obtain ⟨c,e,equal,one⟩ := first
  obtain ⟨d,f,same,two⟩ := second
  obtain ⟨rfl,rfl⟩ := pair_inj (equal.symm.trans same)
  exact unique one two

theorem pointBound (cut : M) :
    ∃ bound, ∀ c e key, lt (pair c e) cut →
      Graph (num 0) e c key → lt key bound := by
  obtain ⟨bound,bounded⟩ := CodeMap.partialBounded pointDefined
    (fun first second => pointUnique first second) cut
  exact ⟨bound,fun c e key small graph =>
    bounded (pair c e) key small ⟨c,e,rfl,graph⟩⟩

#print axioms pointBound
end LTF.RULES.Key
