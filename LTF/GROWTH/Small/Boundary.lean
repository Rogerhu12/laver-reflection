import LTF.GROWTH.Small.InsertBase

/-! At a block boundary, the next low endpoint is one more than
a strictly higher row. Its translated predecessor has short period:
compare one level down and use strict increase before saturation. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)
variable {p : M}

theorem evMultiple (b : le l s) (d : le t l) (h : PowDiv t (S a)) (x : M) :
    PowDiv t (ev C l a x) := by
  have r := le_trans d b
  have j : le t (J C a (num 0)) := by
    apply (evPow C r (zero_le _) _).mp
    rw [show P (num 0 : M) = num 1 from pow_zero _,evOne C r]
    exact (cutZero ..).mpr h
  apply (cutZero ..).mp
  rw [evDown C d]
  exact (evDiv C r x).mpr (le_trans j (C.table.act_mono (zero_le _)))

theorem nextBase (b : le l s) (d : le t l) (pos : lt (num 0) t)
    (hk : PowDiv t k) (hx : PowDiv t x)
    (_nz : lt (num 0) x) (small : lt x (P l)) :
    ∃ y, S y = ev C l x (S k) ∧ lt y (P l) ∧ le x y ∧ PowDiv t y := by
  have one : lt (num 1) (P t) := by
    have g := pow_lt_pow_two pos
    rwa [pow_zero] at g
  have low : cut t (ev C l x (S k)) = num 1 := by
    rw [evDown C d,evFix C (le_trans d b) hx]
    exact (cutLeft t (num 1) hk).trans (smallCut one)
  have hit : ev C l x (S k) ≠ num 0 := by
    intro e
    rw [e,smallCut (two_pow_pos _)] at low
    exact not_lt_of_le (.inr low.symm) zero_lt_one
  obtain ⟨y,q⟩ := pos_is_succ ((zero_le _).resolve_right (Ne.symm hit))
  have g := (evRise C b x (S k)).resolve_left hit
  rw [q,smallCut small] at g
  rw [q] at low
  refine ⟨y,q.symm,lt_trans (lt_succ_self _) (by rw [← q]; exact evBound ..),lt_succ.mp g,?_⟩
  apply (cutZero ..).mp
  exact (cutCancel (y := num 0) (z := num 1) (low.trans
    (by rw [zero_add,smallCut one]))).trans (smallCut (two_pow_pos t))

theorem lowerNext (hs : lt H s) (h : Inserted C H t k a)
    (e : S y = ev C (S H) (ev C (S H) a w) (S k))
    (d : S v = P t) (z : S u = add y (P t)) :
    cut H (S u) = ev C H a (S w) := by
  let i := mul (P t) w
  have g : Offset t (S i) (S w) v := by
    refine ⟨by rw [← d]; exact lt_succ_self v,?_⟩
    rw [succ_add,← add_succ,d,mul_succ]
  have step := h _ _ _ g
  have lo := le_of_lt hs
  have p : cut H (S y) = ev C H k (S i) := by
    rw [e,evDown C (le_of_lt (lt_succ_self _)),evStep C lo k i]
    unfold i
    rw [h.mul]
    exact evCongr C lo ((evDown C (le_of_lt (lt_succ_self _)) a w).trans
      (evSmall ..).symm) rfl
  rw [z,← d,add_succ,← succ_add]
  exact (cutEqLeft (p.trans (evSmall ..).symm) v).trans step

theorem nextPeriod (hs : lt H s) (ph : le p H)
    (h : cut H (S u) = ev C H a (S w))
    (per : ev C (S H) a (P p) = num 0)
    (lo : lt (num 0) w) (hi : lt w (P p)) : ev C (S H) u (P p) = num 0 := by
  rcases zero_or_succ p with rfl|⟨z,rfl⟩
  · rw [show P (num 0 : M) = num 1 from pow_zero _,numeral 0] at hi
    exact (not_lt_of_le (lt_succ.mp hi) lo).elim
  have top := le_of_lt (lt_succ_self H)
  have small := congrArg (cut H) per
  rw [evDown C top,smallCut (two_pow_pos _)] at small
  have nzw : ¬ PowDiv (S z) w := by
    rw [← cutZero,smallCut hi]
    exact fun e => lt_irrefl _ (e ▸ lo)
  have zs := lt_trans (lt_of_lt_of_le (lt_succ_self _) ph) hs
  apply evAtHalf C hs (lt_succ.mpr (le_of_lt (lt_of_lt_of_le (lt_succ_self _) ph)))
  rw [evComposeLow C (le_of_lt hs) h small ph,
     evHalf C zs nzw (powDiv_pow.mpr (le_refl _)),evZero]

#print axioms lowerNext
#print axioms nextPeriod
end LTF.GROWTH.Small
