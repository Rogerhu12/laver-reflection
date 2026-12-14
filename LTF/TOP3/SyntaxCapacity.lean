import LTF.TOP3.SyntaxBox

/-! At peak 9 the remaining allowance starts at tower height 8.
The logarithms of the table bound are then small enough for all
larger internal peaks by the same induction. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {x y z n o k r m d q : M}

private def pressure (n : M) :=
  cap (add (add (num 9) n) (add (num 9) n))

private theorem initialPressure : pressure (num 0 : M) = num 64 := by
  simp only [pressure,add_zero,cap,pad,space,← numeral,← num_add]

private theorem pressureStep (n : M) :
    pressure (S n) = add (pressure n) (num 6) := by
  have six : (num 6 : M) = S (S (S (S (S (S (num 0)))))) := by
    rw [numeral 5,numeral 4,numeral 3,numeral 2,numeral 1,numeral 0]
  simp only [pressure,cap,pad,space,six,add_succ,succ_add,add_zero]

private theorem pressureBound (n : M) :
    le (pressure n) (pow (num 2) (add (num 6) n)) := by
  let B := fun n : M => le (pressure n) (pow (num 2) (add (num 6) n))
  have h : Definable B := by
    unfold Definable B le pressure cap pad space S
    definable
  suffices B n from this
  apply induction_on n h
  · unfold B
    rw [initialPressure,add_zero]
    exact .inr (num_pow 2 6)
  intro i f
  have k : le (num 6) (pow (num 2) (add (num 6) i)) :=
    le_trans (le_add_right ..) (le_of_lt (lt_two_pow_self _))
  unfold B
  rw [pressureStep,add_succ,two_pow_succ]
  exact plusMono f k

theorem towerNextNum {a b : Nat} (e : tower (num a : M) = num b) :
    tower (num (a + 1) : M) = num (2 ^ b) := by
  rw [numeral a,rise,e,← num_pow]

theorem towerFour : tower (num 4 : M) = num 16 :=
  towerNextNum (a := 3) (b := 4) (towerNextNum (a := 2) (b := 2)
    (towerNextNum (a := 1) (b := 1) (towerNextNum (a := 0) (b := 0) start)))

theorem fourUp (n : M) : le (add (num 6) n) (tower (add (num 4) n)) := by
  let P := fun i : M => ∀ x, tower (add (num 4) i) = x → le (add (num 6) i) x
  have q := towerDef (M := M)
  have dp : Definable P := by
    unfold Definable P le
    repeat' first
      | apply app₂ q
      | apply dp_all
      | apply dp_imp
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_add
      | apply dt_var
      | apply dt_const
  suffices P n from this _ rfl
  apply induction_on _ dp
  · intro x h
    rw [← h,add_zero,add_zero,towerFour]
    exact le_of_lt (num_lt.mpr (by decide : 6 < 16))
  intro i prior x h
  rw [← h,add_succ,add_succ]
  exact succ_le_of_lt (lt_of_le_of_lt (prior _ rfl) (higher _))

theorem capAt (n : M) :
    le (cap (add (add (num 9) n) (add (num 9) n))) (tower (add (num 5) n)) := by
  rw [numeral 4,succ_add,rise]
  exact le_trans (pressureBound n) (pow_le_pow_two (fourUp n))

theorem indexAt (n : M) :
    let m := add (add (num 9) n) (add (num 9) n)
    le (pad (add (pair (box m) (box m)) (pair (box m) (box m))))
      (tower (add (num 7) n)) := by
  rw [numeral 6,numeral 5,succ_add,succ_add,rise,rise]
  exact le_trans (tableIndex _) (pow_le_pow_two (pow_le_pow_two (capAt n)))

#print axioms capAt
#print axioms indexAt
end LTF.TOP3.Command.Syntax
