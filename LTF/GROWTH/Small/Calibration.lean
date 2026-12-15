import LTF.GROWTH.Small.Frame
import LTF.GROWTH.Small.Coherent
import LTF.GROWTH.Small.Scaling

/-! Calibration at the final level q(Nb+1). All earlier orbit values,
including the one immediately after b, survive in this table. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

theorem nextAt (h : Next x y) (p : lt y s) : J C (num 1) x = y := by
  obtain ⟨_,_,D,e⟩ := field h
  have q := (succ_inj e).symm
  have l : lt (J D (num 1) x) (S y) := by rw [q]; exact lt_succ_self _
  exact (sameAction D C (le_refl _) (succ_le_of_lt p) l).trans q

theorem scaleRoom (h : le (num 32) (P i)) (p : lt (num 0) b)
    (e : s = S (J C (num 1) (mul (P i) b))) :
    lt (mul (P i) (P i)) s := by
  have l : lt (J C (num 1) (mul (P i) b)) s :=
    lt_of_lt_of_le (lt_succ_self _) (.inr e.symm)
  have u := earlier C l (le_mul_of_pos_right _ p)
  have two : lt (num 2) s :=
    lt_trans (lt_of_lt_of_le (num_lt.mpr (by decide : 2 < 32)) h) (inputLow C u)
  exact lt_of_le_of_lt (le_trans (scaleCapacity h) (exponential C two u)) u

variable {f : M → M}
theorem readLadder (a : Ladder n f) (l : lt (f n) s) (u : lt i n) :
    J C (num 1) (f i) = f (S i) :=
  nextAt C (a.step i u) (lt_of_le_of_lt (a.mono (succ_le_of_lt u)) l)

theorem fixedHead (p : lt (num 0) s) (z : M) :
    J C (C.table.star (num 1) z) (num 0) = num 0 := by
  have q : le (num 1) (val2 s (C.table.star (num 1) z)) := by
    rw [C.table.action_spec]
    exact le_trans (.inr (firstOne C p).symm) (C.table.act_mono (zero_le _))
  exact (C.table.fixed_iff (by rw [numeral 0]; exact succ_le_of_lt p)).mpr q _ zero_lt_one

noncomputable def alpha (z : M) (f : M → M) (i : M) :=
  J C (C.table.star (num 1) z) (f i)

theorem alphaNext (a : Ladder n f) (l : lt (f n) s) (q : lt i n)
    (g : Multiplies C m z) (v : le (f i) m) :
    alpha C z f (S i) = J C (num 1) (mul m (f i)) := by
  unfold alpha
  rw [← readLadder C a l q]
  exact (C.table.act_intertwine ..).trans (congrArg (J C (num 1)) (g _ v))

theorem alphaStart (a : Ladder (tip r) f) (l : lt (f (tip r)) s)
    (p : lt (num 0) s) (g : Multiplies C m z) (high : lt (f (S (S r))) m) :
    alpha C z f (num 1) = num 1 ∧ alpha C z f (num 2) = J C (num 1) m := by
  have q : lt (num 1) (tip r) := by rw [numeral 0]; exact succ_lt_succ (zero_lt_succ _)
  have b := alphaNext C a l (zero_lt_succ _) g (by rw [a.zero]; exact zero_le _)
  rw [a.zero,mul_zero,firstOne C p,← numeral 0] at b
  have u := alphaNext C a l q g
    (le_trans (a.before.mono (lt_succ.mp q)) (le_of_lt high))
  have e := readLadder C a l (zero_lt_succ _)
  rw [a.zero,firstOne C p,← numeral 0] at e
  rw [← numeral 1,← e,mul_one] at u
  exact ⟨b,u⟩

#print axioms scaleRoom
#print axioms alphaStart
end LTF.GROWTH.Small
