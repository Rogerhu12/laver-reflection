import LT.Certificate

/-!
A small first-order arithmetical syntax. A formula with n variable slots
can only refer to Fin n. Under a binder, slot 0 is the new variable.
Numerals and exponentiation are used in the sense of §1.5.
-/

namespace Laver.Arith

abbrev Env (n : Nat) := Fin n → Nat

def push {n : Nat} (x : Nat) (ρ : Env n) : Env (n+1) := Fin.cases x ρ

inductive Term (n : Nat) where
  | var (v : Fin n)
  | num (v : Nat)
  | add (t u : Term n)
  | mul (t u : Term n)
  | pow (t u : Term n)
  deriving Repr, DecidableEq

namespace Term
variable {n : Nat}

def eval (ρ : Env n) : Term n → Nat
  | .var i => ρ i
  | .num v => v
  | .add x y => x.eval ρ + y.eval ρ
  | .mul x y => x.eval ρ * y.eval ρ
  | .pow x y => x.eval ρ ^ y.eval ρ

def lift : Term n → Term (n+1)
  | .var i => .var i.succ
  | .num v => .num v
  | .add x y => .add x.lift y.lift
  | .mul x y => .mul x.lift y.lift
  | .pow x y => .pow x.lift y.lift

@[simp] theorem eval_lift (ρ : Env n) (x : Nat) (t : Term n) :
    t.lift.eval (push x ρ) = t.eval ρ := by
  induction t <;> simp_all [eval, lift, push]

end Term

/-- Bounded arithmetic. In a binder the bounding term is formed in the outer
context, so it cannot mention the new variable. -/
inductive BForm : Nat → Type where
  | eq {n} (x y : Term n) : BForm n
  | lt {n} (x y : Term n) : BForm n
  | neg {n} (p : BForm n) : BForm n
  | and {n} (p q : BForm n) : BForm n
  | imp {n} (p q : BForm n) : BForm n
  | all {n} (t : Term n) (p : BForm (n+1)) : BForm n
  | ex {n} (t : Term n) (p : BForm (n+1)) : BForm n

def BForm.eval {n : Nat} (ρ : Env n) : BForm n → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.eval ρ
  | .and p q => p.eval ρ ∧ q.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .all t p => ∀ x, x < t.eval ρ → p.eval (push x ρ)
  | .ex t p => ∃ x, x < t.eval ρ ∧ p.eval (push x ρ)

/-- Unrestricted first-order formulas, with negation and implication as the
primitive propositional operations. -/
inductive Form : Nat → Type where
  | eq {n} (x y : Term n) : Form n
  | lt {n} (x y : Term n) : Form n
  | neg {n} (p : Form n) : Form n
  | imp {n} (p q : Form n) : Form n
  | all {n} (p : Form (n+1)) : Form n

namespace Form
variable {n : Nat}

def and (p q : Form n) : Form n := .neg (.imp p (.neg q))
def iff (p q : Form n) : Form n := and (.imp p q) (.imp q p)
def ex (p : Form (n+1)) : Form n := .neg (.all (.neg p))

def eval {n : Nat} (ρ : Env n) : Form n → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .all p => ∀ x, p.eval (push x ρ)

theorem eval_and (ρ : Env n) (p q : Form n) :
    (and p q).eval ρ ↔ p.eval ρ ∧ q.eval ρ := by
  simp [and, eval]

theorem eval_ex (ρ : Env n) (p : Form (n+1)) :
    (ex p).eval ρ ↔ ∃ x, p.eval (push x ρ) := by
  simp [ex, eval]

end Form

def BForm.toForm {n : Nat} : BForm n → Form n
  | .eq x y => .eq x y
  | .lt x y => .lt x y
  | .neg p => .neg p.toForm
  | .and p q => .and p.toForm q.toForm
  | .imp p q => .imp p.toForm q.toForm
  | .all t p => .all (.imp (.lt (.var 0) t.lift) p.toForm)
  | .ex t p => .ex (.and (.lt (.var 0) t.lift) p.toForm)

theorem BForm.toForm_correct {n : Nat} (ρ : Env n) (b : BForm n) :
    b.toForm.eval ρ ↔ b.eval ρ := by
  induction b with
  | eq | lt => rfl
  | neg p ih => simp [toForm, Form.eval, eval, ih]
  | imp p q ih jh => simp [toForm, Form.eval, eval, ih, jh]
  | and p q ih jh => rw [toForm, Form.eval_and, eval, ih, jh]
  | all t p ih =>
    rw [toForm, Form.eval, eval]
    apply forall_congr'
    intro x
    rw [Form.eval, Form.eval, Term.eval, Term.eval_lift, ih]
    rfl
  | ex t p ih =>
    rw [toForm, Form.eval_ex, eval]
    apply exists_congr
    intro x
    rw [Form.eval_and, Form.eval, Term.eval, Term.eval_lift, ih]
    rfl

end Laver.Arith
