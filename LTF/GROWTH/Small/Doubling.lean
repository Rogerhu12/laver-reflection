import LTF.GROWTH.Small.Link
import LTF.GROWTH.Small.Consecutive

/-! Taking the first r+1 iterates as one row lets us transport each
of the N consecutive triples. The number of transitions doubles at
every step, but only a single projected action is used at the endpoint. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
open LTF.TOP3.Command (compose)
variable {C} {A : M → M} {K : M}

theorem Spine.double (g : Spine C r K A)
    (t : Trail (Link C A r) n (A (S r)) x)
    (h : Three C (A (S r)) x y) :
    Trail (Link C A r) (add n n) (A (S r)) y := by
  obtain ⟨w,v,a,b⟩ := h
  have l := le_of_lt (g.low (i := S r)
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))))
  have f : ∀ i, le i r → J C w (A i) = A i := fun i u =>
    (C.table.fixed_iff l).mpr (.inr v.symm) _
      (g.inc (lt_succ.mpr u) (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))))
  have z := t.shift (definableAct C w) g.linkDef (fun _ _ e => e.move f)
  rw [a,b] at z
  exact t.trans z g.linkDef

theorem Spine.offset (g : Spine C r K A) (n : M) :
    ∃ w, ∀ i, le (add i n) (tip r) → J C w (A i) = A (add i n) := by
  let Q := fun n => ∃ w, ∀ i, le (add i n) (tip r) → J C w (A i) = A (add i n)
  have f := g.dag
  have df : Definable Q := by unfold Q; small_def
  apply induction_on n df
  · refine ⟨num 0,fun i l => ?_⟩
    rw [add_zero] at l ⊢
    exact C.table.atZero (le_of_lt (g.low l))
  intro d ih
  obtain ⟨u,h⟩ := ih
  obtain ⟨w,e⟩ := compose C.table K u
  refine ⟨w,fun i l => ?_⟩
  rw [add_succ] at l ⊢
  have p := lt_of_lt_of_le (lt_succ_self _) l
  exact (e.action _).trans ((congrArg (J C K) (h i (le_of_lt p))).trans (g.next _ p))

theorem Spine.shuttle (g : Spine C r K A) (a : A (num 1) = num 1)
    (b : A (num 2) = J C (num 1) n) :
    ∃ w, J C w (num 0) = A (S r) ∧ J C w (num 1) = A (S (S r)) ∧
      J C w (J C (num 1) n) = A (tip r) := by
  obtain ⟨w,h⟩ := g.offset (S r)
  have u : add (num 0) (S r) = S r := zero_add _
  have v : add (num 1) (S r) = S (S r) := by rw [numeral 0,succ_add,zero_add]
  have t : add (num 2) (S r) = tip r := by rw [numeral 1,succ_add,v]
  have x := h (num 0) (by rw [u]; exact le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _)))
  have y := h (num 1) (by rw [v]; exact le_of_lt (lt_succ_self _))
  have z := h (num 2) (.inr t)
  rw [u,g.zero] at x
  rw [v,a] at y
  rw [t,b] at z
  exact ⟨w,x,y,z⟩

theorem Spine.buffer (g : Spine C r K A) (l : lt n s) (p : lt (num 2) s)
    (a : A (num 1) = num 1) (b : A (num 2) = J C (num 1) n) :
    Trail (Link C A r) (P n) (A (S r)) (A (tip r)) := by
  obtain ⟨w,u,v,t⟩ := g.shuttle a b
  let Q := fun i => Trail (Link C A r) (P i) (A (S r)) (J C w (J C (num 1) i))
  have df : Definable Q := by
    let X := fun i y => Trail (Link C A r) (P i) (A (S r)) y
    have d := g.linkDef
    have e : Definable₂ X := by
      unfold X
      generalize Link C A r = R at d ⊢
      unfold Trail P Digit S
      definable
    exact mapRel (R := X) e (mapVar 0)
      (mapAct C (mapConst w) (mapAct C (mapConst (num 1)) (mapVar 0)))
  rw [← t]
  apply reach df _ _ (le_refl n)
  · unfold Q
    rw [show P (num 0 : M) = num 1 from pow_zero _,firstOne C g.base,v]
    exact Trail.one g.initial
  intro i h ih
  have tr := (consecutive C (lt_of_le_of_lt (succ_le_of_lt h) l) p).move w
  rw [u] at tr
  unfold Q
  rw [powerStep]
  exact g.double ih tr

#print axioms Spine.buffer
end LTF.GROWTH.Small
