import LTF.TOP3.WireCheck

/-! Reserve one full output code for the terminal arithmetic test.
The bound follows from the literal shape of the outermost row. -/
namespace LTF.TOP3.Wire
open LTF.A.Model LTF.B.HeadCheck LTF.I.References
variable {M : Type} [Ops M] [IsPA M] {p t q r i d c : M}

def amount (q r p : M) :=
  mul (pow (num 2) (pair q (pair r (num 0)))) (S (mul (num 2) p))

def price (q o : M) := amount q (one 0 o) (num 0)

theorem amountRoom (q r p : M) : le (add (amount q r p) q) (row q r p) := by
  let k := pair q (pair r (num 0))
  let u := S (mul (num 2) p)
  have bound : le q (amount q r p) :=
    le_trans (le_of_lt (lt_trans (fst_lt_pair ..) (lt_two_pow_self k)))
      (le_mul_of_pos_right _ (zero_lt_succ _))
  apply le_trans (add_le_add_left bound (amount q r p))
  have e : add (amount q r p) (amount q r p) = mul (pow (num 2) (S k)) u := by
    rw [pow_succ,mul_comm (pow (num 2) k),mul_assoc,mul_comm (num 2),mul_two]
    <;> rfl
  rw [e]
  exact mul_le_mul_right (pow_le_pow_two (succ_le_of_lt (snd_lt_pair _ _))) _

theorem baseRoom (q o : M) : le (num (2^5)) (price q o) := by
  have a : le (num 2) (one 0 o) := by
    rw [numeral 1,numeral 0]
    exact succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt (snd_lt_pair o (num 0)))
      (snd_lt_pair _ _))
  have b : le (num 4) (pair (one 0 o) (num 0)) := by
    rw [pair,mul_zero,← numeral 0,mul_one]
    exact le_trans (.inr (num_pow 2 2)) (pow_le_pow_two a)
  have k : le (num 5) (pair q (pair (one 0 o) (num 0))) := by
    rw [numeral 4]
    exact succ_le_of_lt (lt_of_le_of_lt b (snd_lt_pair _ _))
  rw [price,amount,mul_zero,← numeral 0,mul_one,num_pow]
  exact pow_le_pow_two k

private theorem twoSteps (p : M) :
    le (bill p p) (add (S (mul (num 2) p)) (S (mul (num 2) p))) := by
  rw [mul_comm,mul_two,add_succ,succ_add]
  exact succMono (succMono (le_add_right _ _))

theorem mpRoom (q r p : M) : le (bill (bill p p) p) (amount q r p) := by
  let u := S (mul (num 2) p)
  have b : le (bill p p) (add u u) := twoSteps p
  have e : bill (bill p p) p = add (bill p p) (S (S p)) := by
    simp only [bill,add_succ]
  rw [e]
  apply le_trans (plusMono b (le_trans (succMono (succMono (le_add_right _ _))) b))
  have f : add (add u u) (add u u) = mul (pow (num 2) (num 2)) u := by
    rw [← num_pow,mul_comm]
    change add (add u u) (add u u) = mul u (num (2*2))
    rw [num_mul,← mul_assoc,mul_two,mul_two]
  rw [f]
  have low : le (num 2) (pair q (pair r (num 0))) := by
    rw [numeral 1,numeral 0]
    exact succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt (snd_lt_pair r (num 0)))
      (snd_lt_pair _ _))
  exact mul_le_mul_right (pow_le_pow_two low) _

theorem genRoom (q r p : M) : le (S p) (amount q r p) := by
  apply le_trans _ (mpRoom q r p)
  exact le_trans (succMono (le_add_left _ _)) (le_of_lt (lt_succ_self _))

#print axioms amountRoom
#print axioms baseRoom
#print axioms mpRoom
end LTF.TOP3.Wire
