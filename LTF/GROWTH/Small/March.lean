import LTF.GROWTH.Small.Bridge

/-! A path of columns is represented by a path of row names acting
on the base column. At a successor stage the rightmost factor of
the final product consumes the first block of the long buffer. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose Edge image)

def Follows (A : M → M) (H p q : M) :=
  ∀ i, le i H → J C q (A i) = J C p (target A H i)

variable {C} {A : M → M} {K : M}

theorem Spine.followsDef (g : Spine C r K A) (H : M) : Definable₂ (Follows C A H) := by
  have d := g.dag
  unfold Follows target index bill
  small_def

theorem marchStep (p : Trail (Follows C A H) k (num 0) a)
    (e : le (J C a y) z) (q : Move C A H x y) :
    ∃ w, Trail (Follows C A H) (S k) (num 0) w ∧ le (J C w x) z := by
  obtain ⟨v,l,f⟩ := q
  obtain ⟨w,t⟩ := compose C.table a v
  exact ⟨w,p.snoc (fun i b => (t.action _).trans (congrArg (J C a) (f i b))),
    le_trans (.inr (t.action _)) (le_trans (C.table.act_mono l) e)⟩

theorem Spine.march (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (h : Trail (Link C A r) (mul k (Scale.cost H)) x y) :
    ∃ w, Trail (Follows C A H) k (num 0) w ∧ le (J C w x) y := by
  let Q := fun k => ∀ u, Trail (Link C A r) (mul k (Scale.cost H)) u y →
    ∃ w, Trail (Follows C A H) k (num 0) w ∧ le (J C w u) y
  have f : Definable₂ (fun k u => Trail (Link C A r) (mul k (Scale.cost H)) u y) := by
    have d := g.linkDef
    generalize Link C A r = R at d ⊢
    unfold Trail Digit S
    definable
  have t : Definable₂ (fun k w => Trail (Follows C A H) k (num 0) w) := by
    have d := g.followsDef H
    generalize Follows C A H = R at d ⊢
    unfold Trail Digit S
    definable
  have df : Definable Q :=
    dp_all (dp_imp
      (app₂ (R := fun k u => Trail (Link C A r) (mul k (Scale.cost H)) u y)
        f (dt_var 1) (dt_var 0))
      (dp_ex (dp_and (app₂ (R := fun k w => Trail (Follows C A H) k (num 0) w)
        t (dt_var 2) (dt_var 0))
        (mapLe (mapAct C (mapVar 0) (mapVar 1)) (mapConst y)))))
  refine induction_on k df ?_ ?_ x h
  · intro u a
    rw [zero_mul] at a
    rw [a.empty]
    exact ⟨_,Trail.nil ..,idLe ..⟩
  intro j ih u e
  rw [succ_mul,add_comm] at e
  obtain ⟨v,first,last⟩ := e.split g.linkDef
  obtain ⟨a,p,d⟩ := ih v last
  exact marchStep p d (g.move b first)

theorem Spine.preface (g : Spine C r K A) (b : le (add H (Scale.delta H)) r)
    (h : Trail (Link C A r) n (A (S r)) (A (tip r)))
    (p : le (mul k (Scale.cost H)) n) :
    ∃ w, Trail (Follows C A H) k (num 0) w ∧ lt (J C w (A r)) s := by
  obtain ⟨y,t,_,l⟩ := h.trim g.linkDef p
  obtain ⟨w,u,v⟩ := g.march b t
  have q := g.mono (le_of_lt (lt_succ_self r))
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
  exact ⟨w,u,lt_of_le_of_lt
    (le_trans (C.table.act_mono q) (le_trans v (trailLe l))) g.live⟩

#print axioms Spine.preface
end LTF.GROWTH.Small
