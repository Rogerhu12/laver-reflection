import LTF.GROWTH.Small.Frame

/-! For the long buffer it suffices to remember the common action
through index r and the single transition at the current endpoint.
The value at r itself is not needed to form the later products. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {A : M → M} {K : M}

def Link (A : M → M) (r x y : M) :=
  le x s ∧ ∃ a, (∀ i, lt i r → J C a (A i) = A (S i)) ∧ J C a x = y

variable {C}
theorem Spine.linkDef (g : Spine C r K A) : Definable₂ (Link C A r) := by
  have df := g.dag
  unfold Link
  small_def

theorem Spine.initial (g : Spine C r K A) : Link C A r (A (S r)) (A (S (S r))) := by
  have h := lt_trans (lt_succ_self (S r)) (lt_succ_self _)
  exact ⟨le_of_lt (g.low (le_of_lt h)),K,fun _ b => g.next _ (lt_trans b (belowTip _)),
    g.next _ h⟩

theorem Spine.dummy (g : Spine C r K A) (n : M) : Trail (Link C A r) n s s := by
  refine Trail.trace g.linkDef (F := fun _ => s) (by definable) ?_
  exact fun _ _ => ⟨le_refl _,K,fun _ b => g.next _ (lt_trans b (belowTip _)),
    C.table.action_full (le_refl _) K⟩

theorem Link.move (h : Link C A r x y) (fix : ∀ i, le i r → J C w (A i) = A i) :
    Link C A r (J C w x) (J C w y) := by
  obtain ⟨_,u,h,e⟩ := h
  refine ⟨C.table.action_bound ..,C.table.star w u,fun i b => ?_,
    (C.table.act_intertwine ..).trans (congrArg (J C w) e)⟩
  exact (congrArg (J C (C.table.star w u)) (fix i (le_of_lt b)).symm).trans
    ((C.table.act_intertwine ..).trans
      ((congrArg (J C w) (h i b)).trans (fix _ (succ_le_of_lt b))))

#print axioms Link.move
end LTF.GROWTH.Small
