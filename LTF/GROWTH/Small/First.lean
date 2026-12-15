import LTF.GROWTH.Small.Insert

/-! The first two action values. The formula for the second value
is needed only up to the chosen window. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem firstValue (a : M) : J C a (num 0) = val2 s (S a) := by
  change val2 s (C.op a (pow (num 2) (num 0))) = _
  rw [pow_zero,C.one,resCut,cutValEquiv (le_refl s)]

theorem firstOne (b : lt (num 0) s) : J C (num 1) (num 0) = num 1 := by
  have e : S (num 1 : M) = P (num 1) := (numeral 1).symm.trans (num_pow 2 1)
  rw [firstValue,e]
  exact val2_pow (by rw [numeral 0]; exact succ_le_of_lt b)

theorem secondValue (b : lt (num 0) s) (a : M) :
    J C a (num 1) = J C (C.table.star a (num 1)) (J C a (num 0)) := by
  have v := C.table.act_intertwine a (num 1) (num 0)
  rw [show C.table.action (num 1) (num 0) = num 1 from firstOne C b] at v
  exact v.symm

theorem valFromCut (h : le r s) (lo : lt i r) (e : cut r x = P i) :
    val2 s x = i := by
  have v := cutValEquiv h x
  rw [e,val2_pow (le_of_lt lo)] at v
  exact (valLift h (v ▸ lo)).trans v.symm

theorem leading (b : lt t j) (l : le j s) (e : add (cut j x) (P t) = P j) :
    val2 s x = t := by
  have m := succ_le_of_lt b
  apply valFromCut (le_trans m l) (lt_succ_self _)
  refine (cutCancel (z := P t) (r := S t) (x := x) (y := P t) ?_).trans
    (smallCut (pow_lt_pow_two (lt_succ_self _)))
  rw [cutEqLeft (cutCut m x).symm,e,← two_pow_succ,
    (cutZero ..).mpr (powDiv_pow.mpr m),(cutZero ..).mpr (powDiv_pow.mpr (le_refl _))]

theorem markAt (tj : lt t j) (js : lt j s) (base : PowDiv t k)
    (e : add k (P t) = P j) :
    ev C (S j) k (P t) = P j := by
  rcases zero_le t with tp|z
  · obtain ⟨a,h⟩ := pos_is_succ (two_pow_pos j)
    have f : J C a (num 0) = j := by
      rw [firstValue,← h,val2_pow (le_of_lt js)]
    have r := C.table.act_strict (i := num 0) (q := a) (by rw [← f] at js; exact js)
      zero_lt_one
    change lt (J C a (num 0)) (J C a (num 1)) at r
    rw [f] at r
    have i : lt (add t (P (num 0))) s := by
      rw [show P (num 0 : M) = num 1 from pow_zero _]
      exact lt_of_le_of_lt (succ_le_of_lt tj) js
    have ls := succ_le_of_lt js
    have one : le (P (num 0)) s := by
      rw [show P (num 0 : M) = num 1 from pow_zero _,numeral 0]
      exact succ_le_of_lt (lt_trans tp (lt_trans tj js))
    have g := (evPow C ls one a).mpr (by
      rw [show P (num 0 : M) = num 1 from pow_zero _]
      exact succ_le_of_lt r)
    have v := inserts C tp (powDiv_base _) i ls k a base (h.symm.trans e.symm) g
    rw [v.first ls (h.symm.trans e.symm),e,smallCut (pow_lt_pow_two (lt_succ_self _))]
  rw [← z,show P (num 0 : M) = num 1 from pow_zero _] at e ⊢
  rw [evOne C (succ_le_of_lt js),show S k = P j from e,smallCut (pow_lt_pow_two (lt_succ_self _))]

#print axioms markAt
end LTF.GROWTH.Small
