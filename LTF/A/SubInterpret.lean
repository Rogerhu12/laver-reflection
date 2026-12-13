import LTF.A.Interpret
import LTF.A.SubRelation
import LTF.A.TruthPA

/-!
# Simultaneous instantiation in arbitrary PA models

This checks the arithmetic graph, including formation at the actual
assignment length and the common source and target depth. The sort-two
certificate is interpreted on the entire model.
-/
namespace LTF.A.Model
open Laver.Arith (Term)
variable {M : Type} [Ops M] {n : Nat}

def Formed (b l : M) : Prop := sat (ext b (ext l Fin.elim0)) Outer.syntaxTest.toForm

theorem sat_formed (e : Fin n → M) (b l : Term n) :
    sat e (Outer.formed b l) ↔ Formed (val e b) (val e l) := by
  rw [Outer.formed, Outer.bin, sat_sub, Formed]
  have he : (fun i => val e (Outer.two b l i)) = ext (val e b) (ext (val e l) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hj : j = 0 := Fin.ext (by omega)
      subst j
      rfl
  rw [he]

namespace Inst
def test (e : Fin n → M) (p : Fm n) := sat e p.out

theorem test_toFm (e : Fin n → M) (p : Bd n) : test e p.toFm ↔ bv e p := Iff.rfl
theorem test_or (e : Fin n → M) (p q : Fm n) :
    test e (p.or q) ↔ test e p ∨ test e q := by
  simp only [test,Fm.or,Fm.neg,Fm.out,sat,not_true,imp_false]
  exact Classical.or_iff_not_imp_left.symm
theorem test_eq (e : Fin n → M) (s t : Tm n) : test e (.eq s t) ↔ tv e s = tv e t := Iff.rfl
theorem test_lt (e : Fin n → M) (s t : Tm n) : test e (.lt s t) ↔ lt (tv e s) (tv e t) := Iff.rfl
theorem test_imp (e : Fin n → M) (p q : Fm n) :
    test e (.imp p q) ↔ (test e p → test e q) := Iff.rfl
theorem test_conj (e : Fin n → M) (p q : Fm n) :
    test e (.conj p q) ↔ test e p ∧ test e q := sat_and ..
theorem test_all (e : Fin n → M) (p : Fm (n+1)) :
    test e (.all p) ↔ ∀ x, test (ext x e) p := Iff.rfl
theorem test_ex (e : Fin n → M) (p : Fm (n+1)) :
    test e (.ex p) ↔ ∃ x, test (ext x e) p := sat_ex ..

variable [IsPA M]

theorem test_mark (e : Fin n → M) (s k x d y : Tm n) :
    test e (SG.markG s k x d y) ↔ Has (tv e s) (tv e k) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.markG, test_toFm, bv_bit, tv_pair, Has, key]

theorem test_two (e : Fin n → M) (s : Tm n) (k l r j : Nat) (x d y : Tm n) :
    test e (SG.twoG s k l r j x d y) ↔ Two (tv e s) k l r j (tv e x) (tv e d) (tv e y) := by
  simp only [SG.twoG, Two, test_ex, test_conj, test_eq, test_mark, tv_var,
    tv_add, tv_wk, tv_num, tv_node]
  rfl

theorem test_num (e : Fin n → M) (s x d y : Tm n) :
    test e (SG.numG s x d y) ↔ NS (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.numG, NS, test_or, test_ex, test_conj, test_eq, test_mark, tv_var,
    tv_succ, tv_wk, tv_zero, tv_node]
  rfl

theorem test_term (e : Fin n → M) (a s x d y : Tm n) :
    test e (SG.termG a s x d y) ↔ TS (tv e a) (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.termG, SG.varG, SG.succG, TS, test_or, test_ex, test_conj,
    test_eq, test_lt, test_mark, test_two, test_toFm, bv_get, tv_node, tv_var,
    tv_wk, tv_num, tv_zero, tv_add]
  rfl

theorem test_bd (e : Fin n → M) (s x d y : Tm n) :
    test e (SG.bdG s x d y) ↔ BS (tv e s) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.bdG, BS, test_or, test_conj, test_eq, tv_node, tv_zero, test_two]

theorem test_step (e : Fin n → M) (a s k x d y : Tm n) :
    test e (SG.stepG a s k x d y) ↔
      Step (tv e a) (tv e s) (tv e k) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.stepG, Step, test_or, test_conj, test_eq, tv_num, tv_zero,
    test_num, test_term, test_bd]

theorem test_valid (e : Fin n → M) (a s : Tm n) :
    test e (SG.validG a s) ↔ Valid (tv e a) (tv e s) := by
  simp only [SG.validG, Valid, test_all, test_imp, test_mark, test_step, tv_var, tv_wk]
  rfl

theorem test_cert (e : Fin n → M) (a x d y : Tm n) :
    test e (SG.certG a x d y) ↔ Cert (tv e a) (num 2) (tv e x) (tv e d) (tv e y) := by
  simp only [SG.certG, Cert, test_ex, test_conj, test_mark, test_valid, tv_num,
    tv_var, tv_wk, ext_zero]

end Inst

variable [IsPA M]

theorem formed_num (j : Nat) (p : Block j) : Formed (num p.code : M) (num j) :=
  (sat_formed (M:=M) (n:=0) Fin.elim0 (.num p.code) (.num j)).mp
    (sound (Outer.form_code j p) Fin.elim0)

theorem bv_formG (e : Fin n → M) (b l : Tm n) :
    bv e (formG b l) ↔ Formed (tv e b) (tv e l) := by
  rw [Formed, Outer.syntaxTest, ← Bd.out_toFm, ← bv]
  simp only [formG, Formation.recognizedG, Formation.closedG, Formation.termStepG,
    Formation.bdStepG, bv_all, bv_ex, bv_imp, bv_conj, bv_or, bv_lt, bv_eq, bv_mark,
    tv_var, tv_num, tv_pair, tv_add, tv_pow, tv_wk, tv_node, tv_succ, tv_zero]
  rfl

open Inst (test)

theorem test_subst (e : Fin n → M) (b a q : Tm n) :
    test e (substG b a q) ↔
      ∃ l, Drops (tv e a) l (num 0) ∧ Formed (tv e b) l ∧
        ∃ d x y, tv e b = pair d x ∧ tv e q = pair d y ∧
          Inst.Cert (tv e a) (num 2) x d y := by
  simp only [substG, Inst.test_ex, Inst.test_conj, Inst.test_toFm,
    Inst.test_eq, Inst.test_cert, bv_drop, bv_formG, tv_zero, tv_pair, tv_var, tv_wk]
  rfl

theorem sat_instanceGraph (e : Fin n → M) (b a q : Term n) :
    sat e (Outer.instanceGraph b a q) ↔
      ∃ l, Drops (val e a) l (num 0) ∧ Formed (val e b) l ∧
        ∃ d x y, val e b = pair d x ∧ val e q = pair d y ∧
          Inst.Cert (val e a) (num 2) x d y := by
  rw [Outer.instanceGraph, Outer.tri, sat_sub, ← test, test_subst]
  rfl

end LTF.A.Model
