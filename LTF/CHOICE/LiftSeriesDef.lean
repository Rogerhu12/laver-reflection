import LTF.CHOICE.LiftSeriesGraphs

/-! The induction predicate quantifies over arithmetic names for sets
only. In particular it makes no reference to external generic filters
or to a choice of a lifting condition as a function of the level. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

namespace Series

section
variable {B : M → M → Prop} {E D J : M → M → M → Prop}

omit [IsPA M] in
private theorem common (b : Definable₂ B) (e : Definable₃ E) (j : Definable₃ J) :
    Definable₃ (fun i u p => ∃ v, B (S i) v ∧ E (S i) v u ∧ ∃ z, J i p z ∧ E (S i) v z) := by
  unfold Definable₃ S
  apply dp_ex
  apply dp_and
  · apply app₂ b <;> definable
  apply dp_and
  · apply app₃ e <;> definable
  apply dp_ex
  apply dp_and
  · apply app₃ j <;> definable
  apply app₃ e <;> definable

omit [IsPA M] in
private theorem arithmetic (b : Definable₂ B) (e : Definable₃ E) (d : Definable₃ D)
    (j : Definable₃ J) :
    Definable (fun i => ∃ q, B (S i) q ∧ ∀ t p, B (S i) t → B i p → E (S i) t q →
      (∃ x, D i t x ∧ E i x p) → ∀ u, B (S i) u → E (S i) u t →
        ∃ v, B (S i) v ∧ E (S i) v u ∧ ∃ z, J i p z ∧ E (S i) v z) := by
  unfold Definable S
  apply dp_ex
  apply dp_and
  · apply app₂ b <;> definable
  apply dp_all
  apply dp_all
  apply dp_imp
  · apply app₂ b <;> definable
  apply dp_imp
  · apply app₂ b <;> definable
  apply dp_imp
  · apply app₃ e <;> definable
  apply dp_imp
  · apply dp_ex
    apply dp_and
    · apply app₃ d <;> definable
    apply app₃ e <;> definable
  apply dp_all
  apply dp_imp
  · apply app₂ b <;> definable
  apply dp_imp
  · apply app₃ e <;> definable
  apply app₃ (common b e j) <;> definable

end

theorem masterDef {U : Series w} (c : U.Coding) : Definable U.Master := by
  have h : U.Master = U.Holds := funext fun i => propext (U.holds i)
  rw [h]
  simp only [Definable,Holds,GroundCode.exRead w,GroundCode.allRead w]
  exact arithmetic c.base.member c.order.graph c.down.graph c.maps.graph

end Series
#print axioms Series.masterDef
end LTF.CHOICE.Lift
