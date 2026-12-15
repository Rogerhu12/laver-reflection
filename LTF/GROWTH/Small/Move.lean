import LTF.GROWTH.Small.Phase

/-! A product realizing the whole short motion can be chosen subject
to any given segment of the long buffer, at the stated exact cost. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Move (A : M → M) (H x y : M) :=
  ∃ a, le (J C a x) y ∧ ∀ i, le i H → J C a (A i) = target A H i

variable {C} {A : M → M} {K : M}

theorem Spine.phase (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (h : le j H) (p : Trail (Link C A r) (mul (bill H j) (S H)) x y) :
    Phase C A r H j x y := by
  let Q := fun j => ∀ x, Trail (Link C A r) (mul (bill H j) (S H)) x y →
    Phase C A r H j x y
  have d := g.dag
  have dg : Definable₂ (fun j x => Phase C A r H j x y) := by
    unfold Phase Advance target index bill P
    small_def
  have dt : Definable₂ (fun j x => Trail (Link C A r) (mul (bill H j) (S H)) x y) := by
    have q := g.linkDef
    generalize Link C A r = R at q ⊢
    unfold Trail Digit bill P S
    definable
  have df : Definable Q := dp_all (dp_imp
    (app₂ (R := fun j x => Trail (Link C A r) (mul (bill H j) (S H)) x y)
      dt (dt_var 1) (dt_var 0))
    (app₂ (R := fun j x => Phase C A r H j x y) dg (dt_var 1) (dt_var 0)))
  refine reach df (fun _ u => g.phaseZero b u) ?_ h x p
  intro i ih prev x v
  rw [billStep,add_mul] at v
  obtain ⟨z,left,right⟩ := v.split g.linkDef
  have k := succ_le_of_lt ih
  exact extendPhase ih b (prev z right) (g.glide k (le_trans k (firstBound b)) left)

theorem Spine.move (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (p : Trail (Link C A r) (Scale.cost H) x y) :
    Move C A H x y := by
  obtain ⟨a,_,e,_,v⟩ := g.phase b (le_refl H) p
  exact ⟨a,e,v⟩

theorem Spine.fixed (g : Spine C r K A) (b : le (add H (Scale.delta H)) r) :
    ∃ a, lt a (P s) ∧ Advance C A r H (Scale.delta H) a ∧
      ∀ i, le i H → J C a (A i) = target A H i := by
  obtain ⟨a,p,_,d,f⟩ := g.phase b (le_refl H) (g.dummy _)
  exact ⟨a,p,d,f⟩

#print axioms Spine.move
#print axioms Spine.fixed
end LTF.GROWTH.Small
