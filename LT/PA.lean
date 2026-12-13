import LT.Substitution

/-!
An explicit classical first-order natural deduction calculus with PA axioms
and definitional arithmetic symbols. Proofs are inductive derivations.
This outer calculus is separate from the coded inner Hilbert checker in §1.4.
-/

namespace Laver.Arith

variable {n : Nat}

def next (t : Term n) : Term n := .add t (.num 1)

/-- Under the induction binder, increment just the distinguished variable. -/
def succSub (n : Nat) : Sub (n+1) (n+1) := Fin.cases (next (.var 0)) (fun i => .var i.succ)

theorem succSub_pull (ρ : Env n) (x : Nat) :
    (succSub n).pull (push x ρ) = push (x+1) ρ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Sub.pull, succSub, push, Term.eval]

/-- PA, using S(t)=t+1. All numeral symbols have defining equations.
The last constructor includes parameters and arbitrary formulas. -/
inductive Peano : {n : Nat} → Form n → Prop where
  | numeral {n : Nat} (j : Nat) : Peano (n:=n) (.eq (.num (j+1)) (next (.num j)))
  | nz {n : Nat} (x : Term n) : Peano (.neg (.eq (next x) (.num 0)))
  | inj {n : Nat} (x y : Term n) : Peano (.imp (.eq (next x) (next y)) (.eq x y))
  | add0 {n : Nat} (x : Term n) : Peano (.eq (.add x (.num 0)) x)
  | addS {n : Nat} (x y : Term n) : Peano (.eq (.add x (next y)) (next (.add x y)))
  | mul0 {n : Nat} (x : Term n) : Peano (.eq (.mul x (.num 0)) (.num 0))
  | mulS {n : Nat} (x y : Term n) : Peano (.eq (.mul x (next y)) (.add (.mul x y) x))
  | pow0 {n : Nat} (x : Term n) : Peano (.eq (.pow x (.num 0)) (.num 1))
  | powS {n : Nat} (x y : Term n) : Peano (.eq (.pow x (next y)) (.mul (.pow x y) x))
  | ldef {n : Nat} (x y : Term n) :
      Peano (.iff (.lt x y) (.ex (.eq y.lift (.add x.lift (next (.var 0))))))
  | induction {n : Nat} (p : Form (n+1)) :
      Peano (.imp (p.inst (.num 0)) (.imp (.all (.imp p (p.sub (succSub n)))) (.all p)))

theorem Peano.sound {p : Form n} (h : Peano p) (ρ : Env n) : p.eval ρ := by
  cases h with
  | numeral | nz | inj | add0 | addS | mul0 | mulS | pow0 | powS =>
    simp [Form.eval, Term.eval, next, Nat.pow_succ, Nat.mul_succ, Nat.add_assoc]
  | ldef x y =>
    rw [Form.iff, Form.eval_and]
    simp only [Form.eval, Form.eval_ex, next, Term.eval, Term.eval_lift]
    change (x.eval ρ < y.eval ρ → ∃ z, y.eval ρ = x.eval ρ + (z+1)) ∧
      ((∃ z, y.eval ρ = x.eval ρ + (z+1)) → x.eval ρ < y.eval ρ)
    constructor
    · intro h
      exact ⟨y.eval ρ - x.eval ρ - 1, by omega⟩
    · rintro ⟨z,hz⟩; omega
  | induction p =>
    simp only [Form.eval, Form.eval_inst, Form.eval_sub, Term.eval, succSub_pull]
    intro h0 ih x
    induction x with
    | zero => exact h0
    | succ x hx => exact ih x hx

abbrev Context (n : Nat) := List (Form n)
def raiseCtx (Γ : Context n) : Context (n+1) := Γ.map Form.lift

/-- Classical natural deduction. The additional open-variable rule is
universal elimination into a fresh slot. The weakening rule adds assumptions. -/
inductive Proof : {n : Nat} → Context n → Form n → Prop where
  | hyp {n : Nat} {Γ : Context n} {p : Form n} : p ∈ Γ → Proof Γ p
  | base {n : Nat} {Γ : Context n} {p : Form n} : Peano p → Proof Γ p
  | weak {n : Nat} {Γ Δ : Context n} {p : Form n} : Proof Γ p → (∀ x, x ∈ Γ → x ∈ Δ) → Proof Δ p
  | intro {n : Nat} {Γ : Context n} {p q : Form n} : Proof (p :: Γ) q → Proof Γ (.imp p q)
  | mp {n : Nat} {Γ : Context n} {p q : Form n} : Proof Γ (.imp p q) → Proof Γ p → Proof Γ q
  | pair {n : Nat} {Γ : Context n} {p q : Form n} : Proof Γ p → Proof Γ q → Proof Γ (.and p q)
  | fst {n : Nat} {Γ : Context n} {p q : Form n} : Proof Γ (.and p q) → Proof Γ p
  | snd {n : Nat} {Γ : Context n} {p q : Form n} : Proof Γ (.and p q) → Proof Γ q
  | reductio {n : Nat} {Γ : Context n} {p q : Form n} :
      Proof (.neg p :: Γ) q → Proof (.neg p :: Γ) (.neg q) → Proof Γ p
  | negI {n : Nat} {Γ : Context n} {p q : Form n} :
      Proof (p :: Γ) q → Proof (p :: Γ) (.neg q) → Proof Γ (.neg p)
  | gen {n : Nat} {Γ : Context n} {p : Form (n+1)} : Proof (raiseCtx Γ) p → Proof Γ (.all p)
  | spec {n : Nat} {Γ : Context n} {p : Form (n+1)} : Proof Γ (.all p) → (t : Term n) → Proof Γ (p.inst t)
  | fresh {n : Nat} {Γ : Context n} {p : Form (n+1)} : Proof Γ (.all p) → Proof (raiseCtx Γ) p
  | exI {n : Nat} {Γ : Context n} {p : Form (n+1)} (t : Term n) : Proof Γ (p.inst t) → Proof Γ (.ex p)
  | exE {n : Nat} {Γ : Context n} {p : Form (n+1)} {q : Form n} :
      Proof Γ (.ex p) → Proof (p :: raiseCtx Γ) (Form.lift q) → Proof Γ q
  | refl {n : Nat} {Γ : Context n} (t : Term n) : Proof Γ (.eq t t)
  | replace {n : Nat} {Γ : Context n} (p : Form (n+1)) {t u : Term n} :
      Proof Γ (.eq t u) → Proof Γ (p.inst t) → Proof Γ (p.inst u)

/-- Closed syntactic provability. -/
abbrev PA (p : Form 0) : Prop := Proof [] p

def Holds (ρ : Env n) (Γ : Context n) : Prop := ∀ p, p ∈ Γ → p.eval ρ

theorem Holds.cons {Γ : Context n} {p : Form n} {ρ : Env n} (h : Holds ρ Γ) (hp : p.eval ρ) :
    Holds ρ (p :: Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · exact he.symm ▸ hp
  · exact h _ he

theorem Holds.raise {Γ : Context n} {ρ : Env n} (x : Nat) :
    Holds (push x ρ) (raiseCtx Γ) ↔ Holds ρ Γ := by
  constructor
  · intro h p hp
    exact (Form.eval_lift ρ x p).mp (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (Form.eval_lift ρ x q).mpr (h q hq)

/-- Evaluation in ℕ is sound for the chosen calculus. The converse is not assumed. -/
theorem Proof.sound {Γ : Context n} {p : Form n} (d : Proof Γ p) (ρ : Env n) (h : Holds ρ Γ) :
    p.eval ρ := by
  induction d with
  | hyp hp => exact h _ hp
  | base hp => exact hp.sound ρ
  | weak _ le ih => exact ih ρ (fun x hx => h _ (le x hx))
  | intro _ ih => rw [Form.eval]; intro hp; exact ih ρ (h.cons hp)
  | mp _ _ ih jh => exact (show _ → _ from ih ρ h) (jh ρ h)
  | pair _ _ ih jh => exact (Form.eval_and _ _ _).mpr ⟨ih ρ h,jh ρ h⟩
  | fst _ ih => exact ((Form.eval_and _ _ _).mp (ih ρ h)).1
  | snd _ ih => exact ((Form.eval_and _ _ _).mp (ih ρ h)).2
  | reductio _ _ ih jh =>
    apply Classical.byContradiction
    intro hp
    rename_i n Γ p q _ _
    have hh := h.cons (p:=.neg p) hp
    exact (show ¬_ from jh ρ hh) (ih ρ hh)
  | negI _ _ ih jh =>
    rw [Form.eval]; intro hp
    exact (show ¬_ from jh ρ (h.cons hp)) (ih ρ (h.cons hp))
  | gen _ ih =>
    rw [Form.eval]
    intro x
    exact ih _ ((Holds.raise x).mpr h)
  | spec _ t ih =>
    rw [Form.eval_inst]
    have hh := ih ρ h
    rw [Form.eval] at hh
    exact hh (t.eval ρ)
  | fresh _ ih =>
    rename_i n Γ p _
    let ρ' : Env n := fun i => ρ i.succ
    have e : ρ = push (ρ 0) ρ' := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [ρ', push]
    rw [e] at h ⊢
    have hh := ih ρ' ((Holds.raise _).mp h)
    rw [Form.eval] at hh
    exact hh _
  | exI t _ ih =>
    exact (Form.eval_ex _ _).mpr ⟨t.eval ρ, (Form.eval_inst _ _ _).mp (ih ρ h)⟩
  | exE _ _ ih jh =>
    obtain ⟨x,hx⟩ := (Form.eval_ex _ _).mp (ih ρ h)
    exact (Form.eval_lift _ _ _).mp (jh _ (((Holds.raise x).mpr h).cons hx))
  | refl t => rfl
  | replace p _ _ ih jh =>
    rw [Form.eval_inst]
    have e := ih ρ h
    rw [Form.eval] at e
    rw [← e, ← Form.eval_inst]
    exact jh ρ h

end Laver.Arith
