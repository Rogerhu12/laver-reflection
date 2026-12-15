import LTF.GROWTH.Small.Synchronize

/-! Time arithmetic for the two initial marked columns and all
even-spaced observation columns. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}

def day (i : M) := add (num 4) (mul i (num 2))

theorem dayZero : day (num 0 : M) = num 4 := by rw [day,zero_mul,add_zero]

theorem dayNext (i : M) : day (S i) = S (S (day i)) := by
  unfold day
  rw [succ_mul,← add_assoc,numeral 1,add_succ] <;> rfl

theorem dayHigh (i : M) : le (num 4) (day i) := le_add_right ..

theorem dayPos (i : M) : lt (num 0) (day i) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 4)) (dayHigh _)

theorem dayLe (h : le i j) : le (day i) (day j) :=
  add_le_add_left (mul_le_mul_right h _) _

theorem dayRise (i : M) : lt (day i) (day (S i)) := by
  rw [dayNext]
  exact lt_trans (lt_succ_self _) (lt_succ_self _)

theorem dayStep (h : lt i l) : le (S (S (day i))) (day l) := by
  rw [← dayNext]
  exact dayLe (succ_le_of_lt h)

def reserve (H l : M) := whereAt H (day l) H

theorem reserveEnough (H l : M) : le (add H (Scale.delta H)) (reserve H l) :=
  add_le_add_left (le_mul_of_pos_left (dayPos _) _) _

theorem reservePos (H l : M) : lt (num 0) (reserve H l) :=
  lt_of_lt_of_le (lt_of_lt_of_le (zero_lt_succ _) (le_add_left ..)) (reserveEnough ..)

#print axioms reserveEnough
end LTF.GROWTH.Small
