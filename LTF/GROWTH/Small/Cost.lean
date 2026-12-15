import LTF.GROWTH.Small.Glide

/-! The successive prefix costs are 1 + H · 2^j. Their doubling
identity is exactly the guard inequality on an edge, with equality. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}

def bill (H j : M) := S (mul H (P j))

def index (H j : M) := add j (bill H j)

def target (A : M → M) (H i : M) := A (index H i)

theorem billZero (H : M) : bill H (num 0) = S H := by
  rw [bill,show P (num 0 : M) = num 1 from pow_zero _,mul_one]

theorem billStep (H j : M) : bill H (S j) = add (mul H (P j)) (bill H j) := by
  unfold bill P
  rw [two_pow_succ,mul_add,add_succ]

theorem billLe (h : le i H) : le (bill H i) (Scale.delta H) :=
  succMono (mul_le_mul_left (pow_le_pow_two h) H)

theorem indexZero (H : M) : index H (num 0) = S H := by rw [index,zero_add,billZero]

theorem indexStart (H j : M) : add (S j) (mul H (P j)) = index H j := by
  rw [index,bill,succ_add,add_succ]

theorem indexStep (H j : M) : index H (S j) = add (index H j) (bill H j) := by
  rw [index,billStep,← add_assoc,indexStart]

theorem indexLe (h : le i H) : le (index H i) (add H (Scale.delta H)) :=
  le_trans (add_le_add_right h _) (add_le_add_left (billLe h) _)

theorem indexLt (H : M) (h : lt i j) : lt (index H i) (index H j) :=
  lt_of_lt_of_le (add_lt_add_right h _)
    (add_le_add_left (succMono (mul_le_mul_left (pow_le_pow_two (le_of_lt h)) H)) _)

theorem intoIndex (H j : M) : le j (index H j) := le_add_right ..

theorem indexBound (h : le i H) (b : le (add H (Scale.delta H)) r) :
    le (index H i) r := le_trans (indexLe h) b

theorem firstBound (b : le (add H (Scale.delta H)) r) : le H r :=
  le_trans (le_add_right ..) b

theorem indexBudget (hj : lt j H) (b : le (add H (Scale.delta H)) r) :
    le (add (index H j) (bill H j)) r := by
  rw [← indexStep]
  exact indexBound (succ_le_of_lt hj) b

#print axioms indexStep
end LTF.GROWTH.Small
