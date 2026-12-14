import LTF.TOP3.NameWidth

/-! T3-R. Arithmetic closure at the next internal front. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model
open LTF.H6.Names (ord bag normal domain mem before predOf bit_lt code_of
  ord_inj bag_inj bag_ne_ord mem_ord mem_bag)
variable {M : Type} [Ops M] {a b c d e h i j k l m n r s t u v w x y z : M}

variable [IsPA M]

private theorem basePow (a : le x y) (k : M) : le (pow x k) (pow y k) := by
  apply induction_on (P := fun n => le (pow x n) (pow y n)) k
  · unfold le
    definable
  · rw [pow_zero,pow_zero]
    exact le_refl _
  · intro i ih
    rw [pow_succ,pow_succ]
    exact le_trans (mul_le_mul_right ih _) (mul_le_mul_left a _)

private theorem expPow (h : lt (num 0) b) (a : le x y) : le (pow b x) (pow b y) := by
  rcases a with l|rfl
  · obtain ⟨k,e⟩ := lt_iff_add.mp l
    rw [e,pow_add]
    exact le_mul_of_pos_right _ (pow_pos h _)
  · exact le_refl _

theorem Fits.next (a : Fits u x) : Fits (S u) (S x) :=
  fits_iff.mpr (lt_of_le_of_lt (succ_le_of_lt (fits_iff.mp a)) (widthNext _))

theorem Fits.add (a : Fits u x) (b : Fits u y) : Fits (S u) (A.Model.add x y) := by
  rw [fits_iff,widthStep,grow]
  apply lt_succ.mpr
  have e := le_trans (add_le_add_right (le_of_lt (fits_iff.mp a)) y)
    (add_le_add_left (le_of_lt (fits_iff.mp b)) _)
  exact le_trans e (le_add_right _ _)

theorem Fits.mul (a : Fits u x) (b : Fits u y) : Fits (S u) (A.Model.mul x y) := by
  rw [fits_iff,widthStep,grow]
  apply lt_succ.mpr
  have e := le_trans (mul_le_mul_right (le_of_lt (fits_iff.mp a)) y)
    (mul_le_mul_left (le_of_lt (fits_iff.mp b)) _)
  exact le_trans e (le_trans (le_add_right _ _) (le_add_left _ _))

theorem Fits.pow (a : Fits u x) (b : Fits u y) : Fits (S u) (A.Model.pow x y) := by
  rw [fits_iff,widthStep,grow]
  apply lt_succ.mpr
  have e := le_trans (basePow (le_of_lt (lt_trans (fits_iff.mp a)
    (lt_succ_self _))) y) (expPow (zero_lt_succ _) (le_of_lt (fits_iff.mp b)))
  exact le_trans e (le_trans (le_add_left _ _) (le_add_left _ _))

#print axioms Fits.add
#print axioms Fits.mul
#print axioms Fits.pow
end LTF.TOP3.Command.Names
