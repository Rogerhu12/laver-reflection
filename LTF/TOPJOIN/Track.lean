import LTF.TOPJOIN.Plan

/-! The name of the i-th moved segment is prescribed by a
definable linear recurrence over the ambient arithmetic. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Assignment (Change)
open LTF.LA2.Checker (quant)
variable {M : Type} [Ops M] [IsPA M] {F : M → Prop} {k u D i j n a b c x y z q e f : M}

theorem trackDef : Definable₂ (Track (M := M)) := by
  unfold Definable₂ Track
  definable

theorem firstIn : Track (num 0 : M) first := by
  rw [Track,pow_zero,one_mul]

theorem shifted (x : M) :
    shift x = add (mul (num 4) x) (num 2) := by
  rw [shift,pair,← num_pow,mul_succ,← mul_assoc,← num_mul]

theorem Track.next (g : Track i x) : Track (S i) (shift x) := by
  unfold Track at g
  rw [Track,pow_succ,mul_comm (pow _ _),mul_assoc,← g,shifted,
    mul_add (num 3),add_assoc,mul_add (num 4),← mul_assoc,← mul_assoc,
    ← num_mul,← num_mul,← num_mul,← num_mul,← num_add]

theorem Track.unique (g : Track i x) (q : Track i y) : x = y :=
  mul_left_cancel (num_lt.mpr (by decide : 0 < 3)) (add_right_cancel (Eq.trans g (Eq.symm q)))

theorem atIndex (i : M) : ∃ x, Track i x := by
  apply induction_on (P := fun j : M => ∃ x, Track j x) i
    (dp_ex (app₂ trackDef (dt_var 1) (dt_var 0)))
  · exact ⟨_,firstIn⟩
  rintro i ⟨x,t⟩
  exact ⟨_,t.next⟩

theorem addressBound {t : Nat} (x' : le x y) (z : M) :
    le (address t x z) (address t y z) := by
  have e : le (pair x (pair z (num 0))) (pair y (pair z (num 0))) :=
    mul_le_mul_right (pow_le_pow_two x') _
  exact mul_le_mul_left (add_le_add_right (mul_le_mul_left e _) _) _

#print axioms atIndex
end LTF.TOPJOIN
