import LTF.A.TermValue
import LTF.A.Residual

/-! # Agreement of the two bounded syntaxes in arbitrary PA models

The term representation expands each numeral into successive additions of
one. The bounded formula encoding replaces negation by implication to
falsity. The embedding of numeral constants and the interpretation of the
bounded binders agree in every model of the shared axioms.
-/
namespace LTF.A.Model
open Laver.Arith (Term BForm)
variable {M : Type} [Ops M] [IsPA M] {n : Nat}

@[simp] theorem eval_encodeTerm (e : Fin n → M) (t : Term n) :
    tv e (encodeTerm t) = val e t := by
  induction t <;> simp_all only [encodeTerm, tv_num, tv_var, tv_add, tv_mul, tv_pow, val]

@[simp] theorem bv_encodeBd (e : Fin n → M) (p : BForm n) :
    bv e (encodeBd p) ↔ sat e p.toForm := by
  induction p <;> simp_all only [encodeBd, BForm.toForm, eval_encodeTerm, bv_eq, bv_lt, bv_bot,
    bv_conj, bv_imp, bv_all, bv_ex, sat_and, sat_ex, sat, val, ext_zero, val_lift] <;> rfl

/-- The agreement needed for a three-slot matrix. The first premise
connects the concrete compiled graph with its model-theoretic unfolding.
The second states the bounded truth theorem for this matrix. -/
theorem valid_matrixLaw_of_interpretation (p : BForm 3)
    (read : ∀ (M : Type) [Ops M] [IsPA M] (e : Fin 3 → M) (c z : Term 3),
      sat e (Outer.bdTruth c z) ↔ Holds (val e c) (val e z))
    (h : ∀ (M : Type) [Ops M] [IsPA M] (e : Fin 3 → M),
      Holds (num (encodeBd p).code) (pack e) ↔ bv e (encodeBd p)) :
    Valid (Outer.MatrixLaw (encodeBd p).code p.toForm) := by
  intro M _ _
  rw [Outer.MatrixLaw, sat]
  intro a
  rw [sat]
  intro b
  rw [sat]
  intro c
  rw [sat_iff, read]
  let e := ext c (ext b (ext a (Fin.elim0 : Fin 0 → M)))
  exact (h M e).trans (bv_encodeBd e p)

end LTF.A.Model
