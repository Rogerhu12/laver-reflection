import LTF.GROWTH.Period
import LTF.A.ArithmeticNum

/-! Arithmetic for the scale choice in the small trial proof. In a PA
model the index of the largest usable scale can itself be nonstandard.
All induction and minimization below use definable predicates. -/
namespace LTF.GROWTH.Scale
open LTF.A.Model

variable {M : Type} [Ops M]

def size (m : M) := pow (num 2) (pow (num 2) m)

variable [IsPA M] {m n x y : M}

theorem square (m : M) : size (S m) = mul (size m) (size m) := by
  unfold size
  rw [two_pow_succ,pow_add]

theorem base : size (num 0 : M) = num 2 := by
  rw [size,pow_zero,← num_pow]
  rfl

theorem above (m : M) : lt m (size m) :=
  lt_trans (lt_two_pow_self _) (lt_two_pow_self _)

theorem monotoneProduct (a : le x y) (b : le m n) :
    le (mul x m) (mul y n) :=
  le_trans (mul_le_mul_right a _) (mul_le_mul_left b _)

/-- For exponents at least 5 the exponential exceeds four times
the exponent. This avoids expanding a large power numeral in PA. -/
private theorem fourAux (i : M) :
    lt (mul (num 4) (add (num 5) i)) (pow (num 2) (add (num 5) i)) := by
  apply induction_on (P := fun j : M =>
    lt (mul (num 4) (add (num 5) j)) (pow (num 2) (add (num 5) j))) i (by definable)
  · rw [add_zero,← num_mul,← num_pow]
    exact num_lt.mpr (by decide)
  intro j ih
  have a : le (num 4 : M) (add (num 5) j) :=
    le_trans (.inl (num_lt.mpr (show 4 < 5 by decide))) (le_add_right _ _)
  rw [add_succ,mul_succ,two_pow_succ]
  exact lt_of_lt_of_le (add_lt_add_right ih _) (add_le_add_left
    (le_trans a (.inl (lt_two_pow_self _))) _)

theorem four (h : le (num 5) x) :
    lt (mul (num 4) x) (pow (num 2) x) := by
  rcases h with a | a
  · obtain ⟨j,rfl⟩ := lt_iff_add.mp a
    exact fourAux (S j)
  rw [← a]
  simpa only [add_zero] using fourAux (num 0 : M)

private theorem fourPower (e : M) :
    pow (num 2) (mul (num 4) e) =
    mul (mul (mul (pow (num 2) e) (pow (num 2) e)) (pow (num 2) e)) (pow (num 2) e) := by
  rw [numeral 3,succ_mul,numeral 2,succ_mul,two_mul,pow_add,pow_add,pow_add]

/-- 2N⁴ ≤ 2^N for every dyadic N ≥ 32, in particular at N = 2^(2^m). -/
theorem capacity {e : M} (h : le (num 32) (pow (num 2) e)) :
    let N := pow (num 2) e
    le (mul (mul (mul (mul N N) N) N) (num 2)) (pow (num 2) N) := by
  have a : le (num 5) e := by
    apply le_of_not_lt
    intro small
    have t := pow_lt_pow_two small
    rw [← num_pow] at t
    exact not_lt_of_le h t
  have p := pow_le_pow_two (succ_le_of_lt (four a))
  rw [pow_succ,fourPower] at p
  exact p

#print axioms square
#print axioms capacity
end LTF.GROWTH.Scale
