import Std

namespace LTF.A

/-- Scoped arithmetic terms. Slots count outwards from the innermost binder. -/
inductive Tm (n : Nat) where
  | var (i : Fin n)
  | zero
  | succ (x : Tm n)
  | add (x y : Tm n)
  | mul (x y : Tm n)
  | pow (x y : Tm n)
  deriving DecidableEq, Repr

inductive Bd : Nat → Type where
  | eq {n} (x y : Tm n) : Bd n
  | lt {n} (x y : Tm n) : Bd n
  | imp {n} (p q : Bd n) : Bd n
  | conj {n} (p q : Bd n) : Bd n
  | bot {n} : Bd n
  | all {n} (bound : Tm n) (p : Bd (n+1)) : Bd n
  | ex {n} (bound : Tm n) (p : Bd (n+1)) : Bd n
  deriving Repr

inductive Fm : Nat → Type where
  | eq {n} (x y : Tm n) : Fm n
  | lt {n} (x y : Tm n) : Fm n
  | imp {n} (p q : Fm n) : Fm n
  | conj {n} (p q : Fm n) : Fm n
  | bot {n} : Fm n
  | all {n} (p : Fm (n+1)) : Fm n
  | ex {n} (p : Fm (n+1)) : Fm n
  deriving Repr

abbrev Env (n : Nat) := Fin n → Nat
abbrev Sub (n m : Nat) := Fin n → Tm m
abbrev Ren (n m : Nat) := Fin n → Fin m
variable {n m l : Nat}

def Tm.num (k : Nat) : Tm n := Nat.rec Tm.zero (fun _ t => t.succ) k

def Tm.eval (ρ : Env n) : Tm n → Nat
  | .var i => ρ i
  | .zero => 0
  | .succ t => (t.eval ρ).succ
  | .add s t => s.eval ρ + t.eval ρ
  | .mul s t => s.eval ρ * t.eval ρ
  | .pow s t => s.eval ρ ^ t.eval ρ

def Tm.ren (r : Ren n m) : Tm n → Tm m
  | .var i => .var (r i)
  | .zero => .zero
  | .succ t => .succ (t.ren r)
  | .add s t => .add (s.ren r) (t.ren r)
  | .mul s t => .mul (s.ren r) (t.ren r)
  | .pow s t => .pow (s.ren r) (t.ren r)

def Tm.wk (t : Tm n) : Tm (n+1) := t.ren Fin.succ

@[simp] theorem Tm.eval_num (ρ : Env n) (k : Nat) : (Tm.num k).eval ρ = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

@[simp] theorem Tm.eval_ren (ρ : Env m) (r : Ren n m) (t : Tm n) :
    (t.ren r).eval ρ = t.eval (ρ ∘ r) := by
  induction t <;> simp_all [Tm.eval, Tm.ren]

@[simp] theorem Tm.eval_wk (ρ : Env n) (a : Nat) (t : Tm n) :
    t.wk.eval (Fin.cases a ρ) = t.eval ρ := by
  rw [Tm.wk, Tm.eval_ren]
  rfl

def Bd.eval {n : Nat} (ρ : Env n) : Bd n → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .lt s t => s.eval ρ < t.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .conj p q => p.eval ρ ∧ q.eval ρ
  | .bot => False
  | .all t p => ∀ x, x < t.eval ρ → p.eval (Fin.cases x ρ)
  | .ex t p => ∃ x, x < t.eval ρ ∧ p.eval (Fin.cases x ρ)

def Fm.eval {n : Nat} (ρ : Env n) : Fm n → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .lt s t => s.eval ρ < t.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .conj p q => p.eval ρ ∧ q.eval ρ
  | .bot => False
  | .all p => ∀ x, p.eval (Fin.cases x ρ)
  | .ex p => ∃ x, p.eval (Fin.cases x ρ)

def Bd.toFm {n : Nat} : Bd n → Fm n
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .bot => .bot
  | .imp p q => .imp p.toFm q.toFm
  | .conj p q => .conj p.toFm q.toFm
  | .all t p => .all (.imp (.lt (.var 0) t.wk) p.toFm)
  | .ex t p => .ex (.conj (.lt (.var 0) t.wk) p.toFm)

@[simp] theorem Bd.eval_toFm (ρ : Env n) (b : Bd n) :
    b.toFm.eval ρ ↔ b.eval ρ := by
  induction b <;> simp_all [Bd.toFm, Fm.eval, Bd.eval, Tm.eval]
end LTF.A
