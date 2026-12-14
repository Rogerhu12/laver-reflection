import LTF.TOP3.CommandDelay

/-! Local delay estimates using the actual translated code.
In particular an existential code pays for two intervals of
the length of its body and the two logical steps. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
variable {M W : Type} [Ops M] [IsPA M] {F : Frame M W}
  {s : M → Sign F} {R : M → W → W → Prop}
  {D : Test F} {d a b n m x : M} {w u v : W}

theorem upLe (h : le a b) : le (S a) (S b) :=
  Or.imp succ_lt_succ (congrArg S) h

theorem addPair (x y : M) : lt (add x y) (pair x y) := by
  unfold pair
  rw [mul_succ,two_mul y,add_comm x y]
  exact lt_of_le_of_lt
    (add_le_add_right (le_trans (le_add_right y y)
      (le_mul_of_pos_left (two_pow_pos x) _)) x)
    (add_lt_add_left (lt_two_pow_self x) _)

theorem twicePair (x y : M) : lt (add y y) (pair x y) := by
  unfold pair
  rw [two_mul]
  exact lt_of_lt_of_le (lt_succ_self _) (le_mul_of_pos_left (two_pow_pos _) _)

private theorem binCost (k : Nat) (a b : M) :
    le (S (S (add a b))) (pair (num k) (pair a (pair b (num 0)))) := by
  have e := lt_trans (add_lt_add_left (fst_lt_pair b (num 0)) a)
    (addPair a (pair b (num 0)))
  exact le_trans (upLe (succ_le_of_lt e)) (succ_le_of_lt (snd_lt_pair ..))

theorem arrowCost (a b : M) : le (S (add a b)) (arrow a b) :=
  le_trans (le_of_lt (lt_succ_self _)) (binCost 3 a b)

theorem allCost (x a : M) : le (S a) (quant x a) :=
  le_trans (upLe (le_add_left x a)) (le_trans (le_of_lt (lt_succ_self _)) (binCost 4 x a))

theorem conjCost (a b : M) : le (S (S (add a b))) (conj a b) := by
  have l : lt b (opposite b) := lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  have c : lt (arrow a (opposite b)) (conj a b) :=
    lt_trans (fst_lt_pair ..) (snd_lt_pair ..)
  exact le_trans (upLe (upLe (add_le_add_left (le_of_lt l) a)))
    (le_trans (binCost 3 a (opposite b)) (le_of_lt c))

theorem exCost (x a : M) : le (add a (S (S a))) (existsC x a) := by
  rw [add_succ,add_succ]
  let y := pair (quant x (opposite a)) (num 0)
  have l : lt a y := lt_trans (lt_trans (fst_lt_pair ..) (snd_lt_pair ..))
    (lt_trans (lt_of_lt_of_le (lt_succ_self _) (allCost x (opposite a))) (fst_lt_pair ..))
  exact le_trans (upLe (succ_le_of_lt (lt_of_lt_of_le (add_lt_add_left l a)
    (add_le_add_right (le_of_lt l) y)))) (succ_le_of_lt (twicePair (num 2) y))

theorem exShort (x a : M) : le (S (S a)) (existsC x a) :=
  le_trans (le_add_left _ _) (exCost ..)

#print axioms conjCost
#print axioms exCost
end LTF.TOP3.Command
