import LTF.TOP3.SyntaxRules

/-! An explicit bound for all profile addresses and their tables. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {x y z n o k r m d q : M}

def pad (x : M) := S (S (S (S x)))
def space (m : M) := add (S (S m)) (S (S (add (S m) (S m))))

private theorem four : (num 4 : M) = S (S (S (S (num 0)))) := by
  rw [numeral 3,numeral 2,numeral 1,numeral 0]

private theorem twiceMore (x : M) : le (add x x) (add (add x x) (add x x)) :=
  le_add_right ..

theorem padDouble (h : le x (pow (num 2) y)) :
    le (pad (add x x)) (pow (num 2) (S (S (S y)))) := by
  have s : le (num 4) (pow (num 2) (S (S y))) := by
    have l : le (num 2) (S (S y)) := by
      rw [numeral 1,numeral 0]
      exact succMono (succMono (zero_le y))
    exact le_trans (.inr (num_pow 2 2)) (pow_le_pow_two l)
  have e : pad (add x x) = add (add x x) (num 4) := by
    rw [four,add_succ,add_succ,add_succ,add_succ,add_zero] <;> rfl
  rw [two_pow_succ,e]
  refine plusMono ?_ s
  rw [two_pow_succ,two_pow_succ]
  exact le_trans (plusMono h h) (twiceMore _)

theorem upperPair (x y : M) :
    le (pair x y) (pow (num 2) (add x (S y))) := by
  have h := succ_le_of_lt (add_lt_add_left (lt_two_pow_self y) y)
  rw [pair,pow_add,two_pow_succ,two_mul]
  exact mul_le_mul_left (le_trans h (add_le_add_right (le_of_lt (lt_two_pow_self y)) _)) _

private theorem windowLimit (m : M) : le (window m) (pow (num 2) (space m)) := by
  rw [window,pair,space,pow_add,spread,two_mul]
  apply mul_le_mul_left
  let u := add (S m) (S m)
  have k := two_pow_pos (S u)
  have t : le (S (pow (num 2) (S u))) (pow (num 2) (S (S u))) := by
    rw [two_pow_succ (S u)]
    exact succ_le_of_lt (lt_add_of_pos_right _ k)
  rwa [two_pow_succ u] at t

theorem boxLimit (m : M) : le (box m) (pow (num 2) (S (space m))) := by
  have s : le (num 4) (space m) := by
    have z : le (num 2) (S (S m)) := by
      rw [numeral 1,numeral 0]
      exact succMono (succMono (zero_le _))
    have t : le (num 2) (S (S (add (S m) (S m)))) := by
      rw [numeral 1,numeral 0]
      exact succMono (succMono (zero_le _))
    rw [show (num 4 : M) = add (num 2) (num 2) from num_add 2 2]
    exact plusMono z t
  have h : le (num 5) (pow (num 2) (space m)) := by
    rw [numeral 4]
    exact succ_le_of_lt (lt_of_le_of_lt s (lt_two_pow_self _))
  rw [box,two_pow_succ]
  exact plusMono h (windowLimit m)

def cap (m : M) := pad (space m)

theorem tableIndex (m : M) :
    le (pad (add (pair (box m) (box m)) (pair (box m) (box m))))
      (pow (num 2) (pow (num 2) (cap m))) := by
  have p := padDouble (upperPair (box m) (box m))
  rw [add_succ] at p
  exact le_trans p (pow_le_pow_two (padDouble (boxLimit m)))

theorem widthBelow (m : M) : le (width m) (count m) := by
  have e : le (width m) (pow (num 2) (S (S m))) := by
    have z : S (S m) = add (num 2) m := by
      rw [numeral 1,numeral 0,succ_add,succ_add,zero_add]
    rw [width,z,pow_add,← num_pow]
    exact mul_le_mul_right (le_of_lt (num_lt.mpr (by decide : 3 < 2 ^ 2))) _
  exact le_trans e (le_trans (powPair _ (spread (S m)))
    (le_trans (le_add_left (num 5) (window m)) (le_trans (le_of_lt (fst_lt_pair ..))
      (le_of_lt (lt_two_pow_self _)))))

#print axioms tableIndex
#print axioms widthBelow
end LTF.TOP3.Command.Syntax
