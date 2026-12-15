import LTF.GROWTH.Small.Passage

/-! Pack any definable list of images of the same base column.
All packing here uses the original trial's radix and digit formula. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (Front Saved Edge image segment edgeAt)

def Stored (A : M → M) (H a z : M) := Saved s H z (image C.table a A)

variable {C} {A B F : M → M} {K : M}

theorem Spine.storedDef (g : Spine C r K A) (H : M) :
    Definable₂ (Stored C A H) := by
  have d := g.dag
  unfold Stored Saved image Digit
  small_def

theorem columnOf (p : Front s (num 0) H A) (f : Saved s H x A) :
    ColumnM H s x := by
  intro i l
  exact ⟨_,_,f _ (le_of_lt l),f _ (succ_le_of_lt l),p.inc (lt_succ_self _) (succ_le_of_lt l)⟩

theorem segmentOf (e : Edge C.table (num 0) H A B)
    (u : Saved s H x A) (v : Saved s H y B) : segment H s c x y :=
  (edgeAt (ext y (ext x (ext c (ext s (ext H Fin.elim0)))))
    (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) C.table e.src e.dst u v).mpr e

theorem Spine.grid (g : Spine C r K A) (b : le H r) (p : lt (num 1) s)
    (f : Definable₂ (fun i u => F i = u))
    (last : ∀ i, le i n → lt (J C (F i) (A H)) s) :
    ∃ W, ∀ i, le i n → ∃ x, Digit (pow s (S H)) W i x ∧ Saved s H x (image C.table (F i) A) := by
  let R := fun i x => Stored C A H (F i) x
  have d : Definable₂ R := mapRel (R := Stored C A H) (g.storedDef H)
    (mapOne (F := F) f (mapVar 0)) (mapVar 1)
  have big : lt (num 1) (pow s (S H)) := by
    rw [pow_succ]
    exact lt_of_lt_of_le p (le_mul_of_pos_left (pow_pos g.base _) _)
  have ok (i : M) (l : lt i (S n)) : ∃ x, lt x (pow s (S H)) ∧ R i x := by
    have u := (g.source b).map (last i (lt_succ.mp l))
    exact recordFn (n := H) (F := fun j => J C (F i) (A j)) p
      (graphComp (F := A) (G := J C (F i)) g.dag (definableAct C (F i)))
      (fun _ a => u.bound a)
  obtain ⟨w,_,q⟩ := record big d ok
  exact ⟨w,fun i l => q i (lt_succ.mpr l)⟩

theorem Spine.save (g : Spine C r K A) (b : le H r) (p : lt (num 1) s) :
    ∃ B, Saved s H B A ∧ LTF.GROWTH.Trial.Orbit s c H B := by
  have t := g.source b
  obtain ⟨B,_,f⟩ := recordFn (n := H) p g.dag (fun _ a => t.bound a)
  refine ⟨B,f,columnOf t f,K,A (num 0),g.notZero,g.small,f _ (zero_le _),?_,?_⟩
  · intro i h
    rw [g.zero] at h
    exact (not_lt_zero i h).elim
  intro i l
  have hi := succ_le_of_lt l
  exact ⟨_,_,f _ (le_of_lt l),f _ hi,(C.table.graph g.small _ _).mpr
    ⟨t.bound (le_of_lt l),t.bound hi,g.next i
      (lt_trans (lt_of_lt_of_le l b) (belowTip _))⟩⟩

#print axioms Spine.grid
#print axioms Spine.save
end LTF.GROWTH.Small
