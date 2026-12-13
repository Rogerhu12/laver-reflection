import LTF.A.Compile

/-!
# Syntactic readback of shared templates

Successor chains starting at zero decode as literal numerals. An implication
ending in the bare falsity constructor decodes as negation. No bounded formula
from the shared syntax encodes to bare falsity, so this convention recovers
even a nested implication or negation without any propositional rewriting.
-/

namespace LTF.A
open Laver.Arith (Term Form BForm)
variable {n m : Nat}

private def readSucc : Term n → Term n
  | .num k => .num (k+1)
  | t => Laver.Arith.next t

def restoreTerm : Tm n → Term n
  | .var i => .var i
  | .zero => .num 0
  | .succ t => readSucc (restoreTerm t)
  | .add t u => .add (restoreTerm t) (restoreTerm u)
  | .mul t u => .mul (restoreTerm t) (restoreTerm u)
  | .pow t u => .pow (restoreTerm t) (restoreTerm u)

@[simp] theorem restore_num (k : Nat) :
    restoreTerm (Tm.num k : Tm n) = .num k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg readSucc ih

@[simp] theorem restore_encodeTerm (t : Term n) : restoreTerm (encodeTerm t) = t := by
  induction t <;> simp_all [encodeTerm, restoreTerm]

private theorem eval_readSucc (ρ : Env n) (t : Term n) :
    (readSucc t).eval ρ = (t.eval ρ).succ := by
  cases t <;> rfl

@[simp] theorem eval_restoreTerm (ρ : Env n) (t : Tm n) :
    (restoreTerm t).eval ρ = t.eval ρ := by
  induction t <;> simp_all [restoreTerm, eval_readSucc, Term.eval, Tm.eval]

private def bareBot : Bd n → Bool
  | .bot => true
  | _ => false

private theorem bareBot_iff (p : Bd n) : bareBot p = true ↔ p = .bot := by
  cases p <;> simp [bareBot]

theorem encodeBd_ne_bot (p : BForm n) : encodeBd p ≠ .bot := by
  cases p <;> simp [encodeBd]

def restoreBd {n : Nat} : Bd n → BForm n
  | .eq t u => .eq (restoreTerm t) (restoreTerm u)
  | .lt t u => .lt (restoreTerm t) (restoreTerm u)
  | .imp p q =>
    if bareBot q then .neg (restoreBd p) else .imp (restoreBd p) (restoreBd q)
  | .conj p q => .and (restoreBd p) (restoreBd q)
  | .bot => .neg (.eq (.num 0) (.num 0))
  | .all t p => .all (restoreTerm t) (restoreBd p)
  | .ex t p => .ex (restoreTerm t) (restoreBd p)

@[simp] theorem restore_encodeBd (p : BForm n) : restoreBd (encodeBd p) = p := by
  induction p <;> simp_all [encodeBd, restoreBd, bareBot_iff, encodeBd_ne_bot]

@[simp] theorem eval_restoreBd (ρ : Env n) (p : Bd n) :
    (restoreBd p).eval ρ ↔ p.eval ρ := by
  induction p with
  | imp p q ih jh =>
    rw [restoreBd, Bd.eval]
    split
    · rename_i h
      rw [(bareBot_iff q).mp h, BForm.eval, Bd.eval, ih]
    · rw [BForm.eval, ih, jh]
  | _ => simp_all [restoreBd, BForm.eval, Bd.eval] <;> rfl

theorem restore_sigma :
    Form.ex (.ex (restoreBd sigmaBlock.body).toForm) = Laver.Arith.sigma := by
  change Form.ex (.ex (restoreBd (encodeBd Laver.Arith.matrix)).toForm) = _
  rw [restore_encodeBd]
  rfl


/-- A simultaneous substitution expressed in the coded grammar. -/
def codeArgs (s : Laver.Arith.Sub n m) : Sub n m := fun i => encodeTerm (s i)

theorem encodeTerm_lift (t : Term n) : encodeTerm t.lift = (encodeTerm t).wk := by
  induction t with
  | num k =>
    rw [Term.lift,encodeTerm,encodeTerm,← Tm.sub_up,Tm.sub_num]
  | _ => simp_all [Term.lift, encodeTerm, Tm.wk, Tm.ren]

theorem codeArgs_up (s : Laver.Arith.Sub n m) : (codeArgs s).lift = codeArgs s.up := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (encodeTerm_lift (s j)).symm

theorem encodeTerm_sub (t : Term n) (s : Laver.Arith.Sub n m) :
    (encodeTerm t).sub (codeArgs s) = encodeTerm (t.sub s) := by
  induction t <;> simp_all [encodeTerm,Tm.sub,Term.sub,codeArgs]

private theorem not_bot_sub (p : BForm n) (s : Sub n m) :
    bareBot ((encodeBd p).sub s) = false := by
  cases p <;> rfl

/-- Reading after substitution recovers the actual outer formula with
substituted terms, including the shifts at every bounded quantifier. -/
theorem restore_sub_encodeBd (p : BForm n) (s : Laver.Arith.Sub n m) :
    (restoreBd ((encodeBd p).sub (codeArgs s))).toForm = p.toForm.sub s := by
  induction p generalizing m with
  | eq | lt =>
    simp only [encodeBd, Bd.sub, restoreBd, encodeTerm_sub, restore_encodeTerm,
      BForm.toForm, Form.sub]
  | neg p ih =>
    simp only [encodeBd, Bd.sub, restoreBd, bareBot, BForm.toForm, Form.sub,
      ite_true, ih]
  | imp p q ih jh =>
    simp only [encodeBd, Bd.sub, restoreBd, not_bot_sub, Bool.false_eq_true,
      ite_false, BForm.toForm, Form.sub, ih, jh]
  | and p q ih jh =>
    simp only [encodeBd, Bd.sub, restoreBd, BForm.toForm, Form.and, Form.sub, ih, jh]
  | all t p ih =>
    simp only [encodeBd, Bd.sub, codeArgs_up, restoreBd, encodeTerm_sub, restore_encodeTerm,
      BForm.toForm, Form.sub, Term.sub, ih, Outer.lift_sub]
    rfl
  | ex t p ih =>
    simp only [encodeBd, Bd.sub, codeArgs_up, restoreBd, encodeTerm_sub, restore_encodeTerm,
      BForm.toForm, Form.ex, Form.and, Form.sub, Term.sub, ih, Outer.lift_sub]
    rfl

theorem restore_sigma_inst (k : Nat) :
    Form.ex (.ex (restoreBd (sigmaBlock.close (fun _ => k)).body).toForm) =
      Laver.Arith.sigma.inst (.num k) := by
  let s : Laver.Arith.Sub 1 0 := .plug (.num k)
  have e : (Sub.numerals (n:=1) (m:=0) (fun _ => k)) = codeArgs s := by
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  change Form.ex (.ex (restoreBd ((encodeBd Laver.Arith.matrix).sub
    (((Sub.numerals (n:=1) (m:=0) (fun _ => k)).lift).lift))).toForm) = _
  rw [e, codeArgs_up, codeArgs_up, restore_sub_encodeBd]
  rfl

end LTF.A
