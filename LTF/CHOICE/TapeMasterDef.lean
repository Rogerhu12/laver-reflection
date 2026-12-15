import LTF.CHOICE.TapeMasterData

namespace LTF.CHOICE.Lift.Indexed.Data
open LTF.G LTF.A.Model LTF.RULES LTF.DESCENT Iteration
variable {M X : Type} [Ops M] [IsPA M] {w : World M X}

section
variable {B J : M → M → Prop} {E D : M → M → M → Prop}

omit [IsPA M] in
private theorem common (b : Definable₂ B) (e : Definable₃ E) (j : Definable₂ J) :
    Definable₃ (fun i u p => ∃ v, B (S i) v ∧ E (S i) v u ∧ ∃ z, J p z ∧ E (S i) v z) := by
  unfold Definable₃ S
  apply dp_ex
  apply dp_and
  · apply app₂ b <;> definable
  apply dp_and
  · apply app₃ e <;> definable
  apply dp_ex
  apply dp_and
  · apply app₂ j <;> definable
  apply app₃ e <;> definable

omit [IsPA M] in
private theorem arithmetic (b : Definable₂ B) (e : Definable₃ E) (d : Definable₃ D)
    (j : Definable₂ J) :
    Definable (fun i => ∃ q, B (S i) q ∧ ∀ t p, B (S i) t → B i p → E (S i) t q →
      (∃ x, D i t x ∧ E i x p) → ∀ u, B (S i) u → E (S i) u t →
        ∃ v, B (S i) v ∧ E (S i) v u ∧ ∃ z, J p z ∧ E (S i) v z) := by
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

theorem Coded.masterDef {d : Data w} (h : d.Coded) : Definable d.master := by
  simp only [Definable,master,GroundCode.exRead w,GroundCode.allRead w]
  exact arithmetic h.memberDef h.belowDef h.prefixDef h.shift

#print axioms Coded.masterDef
end LTF.CHOICE.Lift.Indexed.Data
