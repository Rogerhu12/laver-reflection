import LTF.TOP3.CommandHeight

/-! A uniform offset for atomic tests can be added to the original
height once, independently of the number of leaves. -/
namespace LTF.TOP3.Command
open LTF.A.Model LTF.LA2.Checker
open LTF.TOP3.Wire (succMono plusMono)
variable {M : Type} [Ops M] [IsPA M] {a b c x y d H r : M}

private theorem twicePairLow (k : M) (hk : lt (num 0) k) (m : le x (S (S y))) :
    le (add x x) (S (S (pair k y))) := by
  have h : le (num 2) (pow (num 2) k) := by
    have k₁ := succ_le_of_lt hk
    rw [← numeral 0] at k₁
    exact le_trans (.inr (num_pow 2 1)) (pow_le_pow_two k₁)
  have l : le (add (S y) (S y)) (pair k y) := by
    rw [← two_mul,pair]
    exact le_trans (mul_le_mul_right h _)
      (mul_le_mul_left (succMono (le_mul_of_pos_left zero_lt_two _)) _)
  have z := plusMono m m
  rw [add_succ,succ_add] at z
  exact le_trans z (succMono (succMono l))

theorem heightPair (a b : M) :
    le (S (S (add a b))) (pair a (pair b (num 0))) := by
  have l := succMono (add_le_add_left (succ_le_of_lt (fst_lt_pair b (num 0))) a)
  rw [add_succ] at l
  exact le_trans l (Height.pairSum ..)

theorem depthTwice (c : M) : le (add (depth c) (depth c)) (S (S c)) := by
  by_cases h : Height.Nonleaf c
  · rcases h with ⟨a,rfl⟩|⟨a,b,rfl⟩|⟨i,a,rfl⟩
    · rw [depthNeg]
      have l := le_trans (depthLow a) (succ_le_of_lt (fst_lt_pair a (num 0)))
      exact twicePairLow (num 2) zero_lt_two
        (succMono (le_trans l (le_of_lt (lt_succ_self _))))
    · rw [depthImp]
      have l := plusMono (depthLow a) (depthLow b)
      rw [add_succ,succ_add] at l
      exact twicePairLow (num 3) (num_lt.mpr (by decide))
        (succMono (succMono (le_trans l (heightPair a b))))
    · rw [depthAll]
      have l := le_trans (depthLow a) (succ_le_of_lt (fst_lt_pair a (num 0)))
      exact twicePairLow (num 4) (num_lt.mpr (by decide))
        (succMono (succMono (le_trans l (le_of_lt (snd_lt_pair ..)))))
  rw [depthLeaf h,numeral 0,add_succ,succ_add,zero_add]
  exact succMono (succMono (zero_le _))

theorem heightRoom (half : lt (add r r) d) (hc : lt c d) :
    le (add r (depth c)) d := by
  have upper : le (add (add r r) (S (S c))) (add d d) := by
    have m := plusMono (succ_le_of_lt half) (succ_le_of_lt hc)
    rw [add_succ,succ_add] at m
    rw [add_succ,add_succ]
    exact m
  have l := le_trans (add_le_add_left (depthTwice c) (add r r)) upper
  rw [← two_mul,← two_mul,← mul_add] at l
  apply le_of_not_lt
  intro bad
  have z := mul_lt_mul_of_pos_left bad zero_lt_two
  rw [two_mul d] at z
  exact not_lt_of_le l z

theorem offsetAffordable (half : lt (add r r) d) (hd : lt d H) (hc : lt c d) :
    lt (add r (depth c)) H :=
  lt_of_le_of_lt (heightRoom half hc) hd

#print axioms depthTwice
#print axioms heightRoom
end LTF.TOP3.Command
