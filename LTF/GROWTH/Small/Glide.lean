import LTF.GROWTH.Small.Advance

/-! The factor at index j consumes at most H+1 transitions. The
same j acts as the threshold of the translated part of the spine. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {C} {A : M → M} {K : M}

theorem Advance.raise (a₀ : Advance C A r (num 0) j a)
    (f : ∀ i, lt i r → J C d (A i) = A (S i)) :
    Advance C A r j (num 1) (C.table.star a d) := by
  intro i h l
  change le (S i) r at l
  change _ = A (S i)
  obtain ⟨m,e⟩ := difference h
  rw [add_comm] at e
  rw [e] at l ⊢
  have p := lt_of_lt_of_le (lt_succ_self _) l
  have b := f m (lt_of_le_of_lt (le_add_right ..) p)
  have first := a₀ m (zero_le _) (le_of_lt p)
  have last := a₀ (S m) (zero_le _) (by rw [succ_add]; exact l)
  rw [succ_add] at last
  exact (congrArg (J C (C.table.star a d)) first.symm).trans
    ((C.table.act_intertwine ..).trans ((congrArg (J C a) b).trans last))

theorem Spine.glideOne (g : Spine C r K A) (jH : le j H) (jr : le j r)
    (h : Trail (Link C A r) (S H) x y) : Glide C A r j (num 1) x y := by
  obtain ⟨u,v,⟨xs,d,f,e⟩,path,vy⟩ := g.slice h jH
  obtain ⟨a,adv,b⟩ := g.rawShift path
  have first := adv (num 0) (zero_le _) (by rw [zero_add]; exact jr)
  rw [zero_add,g.zero] at first
  let w := C.table.star a d
  have fix (i : M) (l : lt i j) : J C w (A i) = A i := by
    have p := g.inc l (le_trans jr (le_of_lt (belowTip _)))
    rw [← first] at p
    exact C.table.fix_lift (q := d) (zero_le s)
      (fun z hz => (not_lt_zero z hz).elim) a _ p
  have t : J C w (J C a x) = J C a u :=
    (C.table.act_intertwine ..).trans (congrArg (J C a) e)
  exact ⟨w,C.table.star_lt ..,fix,adv.raise f,le_trans (C.table.act_mono
    (C.table.act_ge xs a)) (le_trans (.inr t) (le_trans b vy))⟩

theorem Spine.glide (g : Spine C r K A) (jH : le j H) (jr : le j r)
    (h : Trail (Link C A r) (mul n (S H)) x y) : Glide C A r j n x y := by
  let Q := fun n => ∀ v, Trail (Link C A r) (mul n (S H)) x v → Glide C A r j n x v
  have d := g.dag
  have dg : Definable₂ (fun n v => Glide C A r j n x v) := by
    unfold Glide Advance
    small_def
  have dt : Definable₂ (fun n v => Trail (Link C A r) (mul n (S H)) x v) := by
    have q := g.linkDef
    generalize Link C A r = R at q ⊢
    unfold Trail Digit S
    definable
  have df : Definable Q := dp_all (dp_imp
    (app₂ (R := fun n v => Trail (Link C A r) (mul n (S H)) x v) dt (dt_var 1) (dt_var 0))
    (app₂ (R := fun n v => Glide C A r j n x v) dg (dt_var 1) (dt_var 0)))
  refine induction_on n df ?_ ?_ y h
  · intro v e
    rw [zero_mul] at e
    rw [← e.empty]
    exact ⟨_,two_pow_pos _,fun _ l =>
      C.table.atZero (le_of_lt (g.bound (le_trans (le_of_lt l) jr))),g.idAdvance _,idLe ..⟩
  intro i ih v e
  rw [succ_mul] at e
  obtain ⟨z,a,b⟩ := e.split g.linkDef
  exact (ih _ a).combine (g.glideOne jH jr b)

#print axioms Spine.glide
end LTF.GROWTH.Small
