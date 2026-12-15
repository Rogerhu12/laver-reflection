import LTF.GROWTH.Small.Distance

/-! Equality at the square leaves no room for a nonzero block
above the first N bits. -/
namespace LTF.GROWTH.Small
open LTF.A.Model
open LTF.E.Coded.PAQuery
variable {M : Type} [Ops M] [IsPA M] {s c a b d x y z i j k r n m t u v w l H : M} {T : Table s c}
open Checked
variable (C : Spec s c)

def Leap (n t a : M) :=
  le (mul n n) (J C a n) ∧
    ((t ≠ num 0 ∨ le (P n) (cut (mul n n) a)) → lt (mul n n) (J C a n))

theorem totalGap (h : J C a (num 0) = t) (g : le (add t n) (J C a (num 1)))
    (live : lt (J C a k) s) : le (add t (mul n k)) (J C a k) := by
  have u := spanGap C (i := num 0) (k := k) h g (by rw [zero_add]; exact live)
  rwa [h,zero_add] at u

theorem totalExact (h : J C a (num 0) = num 0)
    (g : le (add (num 0) n) (J C a (num 1))) (live : lt (J C a n) s)
    (full : J C a n = mul n n) (l : le i n) : J C a i = mul n i := by
  have low := totalGap C h g (earlier C live l)
  rw [zero_add] at low
  apply le_antisymm _ low
  obtain ⟨k,e⟩ := difference l
  have r := spanGap C (i := i) (k := k) h g (by rw [← e]; exact live)
  have u : J C a (add i k) = add (mul n i) (mul n k) := by
    rw [← mul_add,← e,full]
  rw [u] at r
  exact le_of_not_lt fun bad => not_lt_of_le r (add_lt_add_right bad _)

theorem noBlock (h : J C a (num 0) = num 0)
    (g : le (add (num 0) n) (J C a (num 1))) (live : lt (J C a n) s)
    (full : J C a n = mul n n) (l : lt i n) (pos : lt (num 0) i) :
    cut (mul n (S i)) a = cut (mul n i) a := by
  have r := earlier C live (succ_le_of_lt l)
  obtain ⟨j,ij,si,m⟩ := moveIndex C (inputLow C r)
  let v := C.table.star a j
  have u : J C v (J C a (num 0)) = J C a i :=
    (C.table.act_intertwine ..).trans (congrArg (J C a) ij)
  have w : J C v (J C a (num 1)) = J C a (S i) :=
    (C.table.act_intertwine ..).trans (congrArg (J C a) si)
  rw [h,totalExact C h g live full (le_of_lt l)] at u
  rw [totalExact C h g live full (succ_le_of_lt l),mul_succ] at w r
  have q : le (J C v (add (num 0) n)) (add (mul n i) n) :=
    le_trans (C.table.act_mono g) (.inr w)
  have f := filled C (j := mul n i) (a := v) (i := num 0) (.inr u.symm) q r
  have odd := m pos
  have test : lt (J C a (val2 s j)) (add (mul n i) n) := by
    rw [odd,h]
    exact lt_of_le_of_lt (zero_le _) (lt_add_of_pos_right _ (lt_trans pos l))
  have z := higher C (le_of_lt r) test
  have hi : lt (cut (add (mul n i) n) a) (P (mul n i)) :=
    lt_trans z (lt_of_le_of_lt
      (cutThin (le_of_lt (lt_succ_self _)) v)
      (by rw [f]; exact cutBound ..))
  rw [mul_succ]
  exact cutLower hi (le_add_right ..)

theorem noHighBits (h : J C a (num 0) = num 0)
    (g : le (add (num 0) n) (J C a (num 1))) (live : lt (J C a n) s)
    (full : J C a n = mul n n) : lt (cut (mul n n) a) (P n) := by
  let R := fun i => lt (cut (mul n i) a) (P n)
  have d : Definable R := by unfold R; small_def
  apply reach d _ _ (le_refl n)
  · unfold R
    rw [mul_zero]
    exact lt_of_lt_of_le (cutBound ..) (pow_le_pow_two (zero_le _))
  intro i l ih
  unfold R
  rcases zero_le i with pos|e
  · rw [noBlock C h g live full l pos]
    exact ih
  rw [← e,← numeral 0,mul_one]
  exact cutBound ..

#print axioms noHighBits
end LTF.GROWTH.Small
