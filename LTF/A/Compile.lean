import LTF.A.Block
import LTF.A.Outer

/-! The coded grammar has 0, S and falsity. The outer grammar has literal
numerals and negation. The encoders below specify both directions explicitly.
Only LT.Proof will be used for outer derivations. -/
namespace LTF.A
open Laver.Arith (Term Form BForm push empty)
variable {n : Nat}

def Tm.out : Tm n → Term n
  | .var i => .var i
  | .zero => .num 0
  | .succ t => .add t.out (.num 1)
  | .add x y => .add x.out y.out
  | .mul x y => .mul x.out y.out
  | .pow x y => .pow x.out y.out

def Fm.out {n : Nat} : Fm n → Form n
  | .eq x y => .eq x.out y.out
  | .lt x y => .lt x.out y.out
  | .imp p q => .imp p.out q.out
  | .conj p q => .and p.out q.out
  | .bot => .neg (.eq (.num 0) (.num 0))
  | .all p => .all p.out
  | .ex p => .ex p.out

def Bd.out {n : Nat} : Bd n → BForm n
  | .eq x y => .eq x.out y.out
  | .lt x y => .lt x.out y.out
  | .imp p q => .imp p.out q.out
  | .conj p q => .and p.out q.out
  | .bot => .neg (.eq (.num 0) (.num 0))
  | .all t p => .all t.out p.out
  | .ex t p => .ex t.out p.out

@[simp] theorem Tm.eval_out (ρ : Env n) (t : Tm n) : t.out.eval ρ = t.eval ρ := by
  induction t <;> simp_all [out, Term.eval, eval]

@[simp] theorem Fm.eval_out (ρ : Env n) (p : Fm n) : p.out.eval ρ ↔ p.eval ρ := by
  induction p <;> simp_all [out, Form.eval_and, Form.eval_ex, Form.eval, eval] <;> rfl

@[simp] theorem Bd.eval_out (ρ : Env n) (p : Bd n) : p.out.eval ρ ↔ p.eval ρ := by
  induction p <;> simp_all [out, BForm.eval, eval] <;> rfl

def encodeTerm : Term n → Tm n
  | .var i => .var i
  | .num k => .num k
  | .add x y => .add (encodeTerm x) (encodeTerm y)
  | .mul x y => .mul (encodeTerm x) (encodeTerm y)
  | .pow x y => .pow (encodeTerm x) (encodeTerm y)

def encodeBd {n : Nat} : BForm n → Bd n
  | .eq x y => .eq (encodeTerm x) (encodeTerm y)
  | .lt x y => .lt (encodeTerm x) (encodeTerm y)
  | .neg p => .imp (encodeBd p) .bot
  | .and p q => .conj (encodeBd p) (encodeBd q)
  | .imp p q => .imp (encodeBd p) (encodeBd q)
  | .all t p => .all (encodeTerm t) (encodeBd p)
  | .ex t p => .ex (encodeTerm t) (encodeBd p)

@[simp] theorem eval_encodeTerm (ρ : Env n) (t : Term n) :
    (encodeTerm t).eval ρ = t.eval ρ := by
  induction t <;> simp_all [encodeTerm, Term.eval, Tm.eval]

@[simp] theorem eval_encodeBd (ρ : Env n) (p : BForm n) :
    (encodeBd p).eval ρ ↔ p.eval ρ := by
  induction p <;> simp_all [encodeBd, BForm.eval, Bd.eval] <;> rfl

/-- The two witness slots and the bounded matrix come from LT.LTForm. -/
def sigmaBlock : Block 1 := ⟨2, encodeBd Laver.Arith.matrix⟩

theorem sigmaBlock_eval (ρ : Env 1) :
    sigmaBlock.toFm.eval ρ ↔ Laver.Arith.sigma.eval ρ := by
  change (Fm.ex (.ex (encodeBd Laver.Arith.matrix).toFm)).eval ρ ↔ _
  simp only [Laver.Arith.sigma, Fm.eval, Form.eval_ex, Bd.eval_toFm, eval_encodeBd,
    BForm.toForm_correct] <;> rfl

theorem substCode_sigmaBlock (k : Nat) :
    substCode sigmaBlock.code (Code.cons k 0) =
      (sigmaBlock.close (fun _ => k)).code := by
  rw [← Env.code_singleton, substCode_code]

theorem trSigma1_sigmaBlock (k : Nat) :
    trSigma1 sigmaBlock.code (Code.cons k 0) ↔ Laver.Arith.sigma.eval (push k empty) := by
  rw [← Env.code_singleton, trSigma1_code, sigmaBlock_eval]
  have e : (fun _ : Fin 1 => k) = push k empty := by
    funext i
    have : i = 0 := Fin.ext (by omega)
    rw [this]
    rfl
  rw [e]

theorem trSigma1_period (k : Nat) :
    trSigma1 sigmaBlock.code (Code.cons k 0) ↔
      ∃ s, 1 ≤ s ∧ 2^k ≤ Laver.period s := by
  rw [trSigma1_sigmaBlock, Laver.Arith.sigma_correct]
end LTF.A
