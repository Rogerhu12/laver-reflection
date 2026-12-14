import LTF.TOP3.SyntaxPath

/-! Bound the position codes of either immediate subtree on the
same internal scale as the enclosing formula. -/
namespace LTF.TOP3.Command.Syntax
open LTF.A.Model
open Wire (plusMono succMono)
variable {M : Type} [Ops M] [IsPA M] {m n p a b i : M}

def spread (n : M) := pow (num 2) (add n n)
def Place (m n p : M) := le n (S m) ∧ lt p (spread n)
def window (m : M) := pair (S (S m)) (spread (S m))

theorem Place.root (m : M) : Place m (num 0) (num 0) :=
  ⟨zero_le _,two_pow_pos _⟩

theorem Place.index (a : Place m n p) : lt (pair n p) (window m) :=
  pair_lt_pair (lt_succ.mpr a.1)
    (lt_of_lt_of_le a.2 (pow_le_pow_two (plusMono a.1 a.1)))

private theorem spreadNext (n : M) :
    spread (S n) = mul (num 2) (mul (num 2) (spread n)) := by
  rw [spread,spread,succ_add,add_succ,two_pow_succ,two_pow_succ,two_mul,two_mul]

private theorem twoAtOne : pow (num 2 : M) (num 1) = num 2 := (num_pow 2 1).symm

private theorem rightSpace (h : lt p (spread n)) :
    lt (pair (num 1) p) (spread (S n)) := by
  rw [spreadNext,pair,twoAtOne]
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  have lower := mul_le_mul_left (succ_le_of_lt h) (num 2)
  have e (u : M) : add u (num 2) = S (S u) := by
    rw [numeral 1,numeral 0,add_succ,add_succ,add_zero]
  rw [mul_succ,e] at lower
  exact lt_of_lt_of_le (lt_succ_self _) lower

theorem Place.right (h : Place m n p) : Place (S m) (S n) (pair (num 1) p) :=
  ⟨succMono h.1,rightSpace h.2⟩

theorem Place.left (h : Place m n p) : Place (S m) (S n) (pair (num 0) p) := by
  refine ⟨succMono h.1,lt_trans ?_ (rightSpace h.2)⟩
  exact mul_lt_mul_of_pos_right (pow_lt_pow_two zero_lt_one) (zero_lt_succ _)

theorem Place.first (m : M) :
    Place m (S (num 0)) (pair (num 0) (num 0)) :=
  ⟨succMono (zero_le _),((Place.root m).left).2⟩

theorem Place.second (m : M) :
    Place m (S (num 0)) (pair (num 1) (num 0)) :=
  ⟨succMono (zero_le _),((Place.root m).right).2⟩

#print axioms Place.index
#print axioms Place.left
#print axioms Place.right
end LTF.TOP3.Command.Syntax
