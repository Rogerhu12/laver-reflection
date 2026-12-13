import LT.Syntax

/-! Capture-free substitution in the first-order arithmetic syntax. -/

namespace Laver.Arith

abbrev Sub (n m : Nat) := Fin n → Term m

variable {n m : Nat}

def Sub.up (σ : Sub n m) : Sub (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (σ i).lift)

def Sub.shift (n : Nat) : Sub n (n+1) := fun i => .var i.succ

def Sub.plug (t : Term n) : Sub (n+1) n := Fin.cases t Term.var

def Sub.pull (σ : Sub n m) (ρ : Env m) : Env n := fun i => (σ i).eval ρ

theorem Sub.pull_up (σ : Sub n m) (ρ : Env m) (x : Nat) :
    (σ.up).pull (push x ρ) = push x (σ.pull ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [pull, up, push, Term.eval_lift]

theorem Sub.pull_shift (ρ : Env n) (x : Nat) :
    (Sub.shift n).pull (push x ρ) = ρ := by
  funext i
  simp [pull, shift, Term.eval, push]

theorem Sub.pull_plug (ρ : Env n) (t : Term n) :
    (Sub.plug t).pull ρ = push (t.eval ρ) ρ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [pull, plug, push, Term.eval]

def Term.sub (σ : Sub n m) : Term n → Term m
  | .var i => σ i
  | .num v => .num v
  | .add x y => .add (x.sub σ) (y.sub σ)
  | .mul x y => .mul (x.sub σ) (y.sub σ)
  | .pow x y => .pow (x.sub σ) (y.sub σ)

theorem Term.eval_sub (σ : Sub n m) (ρ : Env m) (t : Term n) :
    (t.sub σ).eval ρ = t.eval (σ.pull ρ) := by
  induction t <;> simp_all [Term.eval, Term.sub, Sub.pull]

-- The binder case is where capture avoidance takes place.
def Form.sub {n m : Nat} (σ : Sub n m) : Form n → Form m
  | .eq x y => .eq (x.sub σ) (y.sub σ)
  | .lt x y => .lt (x.sub σ) (y.sub σ)
  | .neg p => .neg (p.sub σ)
  | .imp p q => .imp (p.sub σ) (q.sub σ)
  | .all p => .all (p.sub σ.up)

theorem Form.eval_sub (σ : Sub n m) (ρ : Env m) (p : Form n) :
    (p.sub σ).eval ρ ↔ p.eval (σ.pull ρ) := by
  induction p generalizing m with
  | eq | lt => simp [Form.eval, Form.sub, Term.eval_sub]
  | neg p ih => simp [Form.eval, Form.sub, ih]
  | imp p q ih jh => simp [Form.eval, Form.sub, ih, jh]
  | all p ih =>
    rw [Form.sub, Form.eval, Form.eval]
    apply forall_congr'
    intro x
    rw [ih, Sub.pull_up]

def Form.lift (p : Form n) := p.sub (Sub.shift n)
def Form.inst (p : Form (n+1)) (t : Term n) := p.sub (Sub.plug t)

@[simp] theorem Form.eval_lift (ρ : Env n) (x : Nat) (p : Form n) :
    p.lift.eval (push x ρ) ↔ p.eval ρ := by
  rw [lift, eval_sub, Sub.pull_shift]

@[simp] theorem Form.eval_inst (ρ : Env n) (t : Term n) (p : Form (n+1)) :
    (p.inst t).eval ρ ↔ p.eval (push (t.eval ρ) ρ) := by
  rw [inst, eval_sub, Sub.pull_plug]

end Laver.Arith
