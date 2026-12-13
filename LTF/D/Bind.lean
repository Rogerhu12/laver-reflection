import LTF.D.Order

namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add mul pow)

variable {n m : Nat} {Γ : Context n}

theorem cancelTerm (t : Term n) (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m n)
    (h : ∀ i, (σ i).sub τ = .var i) : (t.sub σ).sub τ = t := by
  induction t <;> simp_all [Term.sub]

theorem cancelUp (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m n)
    (h : ∀ i, (σ i).sub τ = .var i) :
    ∀ i, (σ.up i).sub τ.up = .var i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [show σ.up j.succ = (σ j).lift by simp [Sub.up], upTerm, h] <;> rfl

theorem cancelForm (p : Form n) (σ : Laver.Arith.Sub n m) (τ : Laver.Arith.Sub m n)
    (h : ∀ i, (σ i).sub τ = .var i) : (p.sub σ).sub τ = p := by
  induction p generalizing m with
  | eq x y | lt x y => simp only [Form.sub, cancelTerm _ σ τ h]
  | neg p ih => simp only [Form.sub, ih σ τ h]
  | imp p q ih jh => simp only [Form.sub, ih σ τ h, jh σ τ h]
  | all p ih => simp only [Form.sub, ih σ.up τ.up (cancelUp σ τ h)]

theorem restore (p : Form n) (u : Term n) : p.lift.inst u = p :=
  cancelForm p (Sub.shift n) (Sub.plug u) (by intro i; simp [Sub.shift, Term.sub, Sub.plug])

theorem restoreBody (p : Form (n+1)) (t : Term n) :
    (p.sub (Sub.shift n).up).sub (Sub.plug t).up = p :=
  cancelForm p (Sub.shift n).up (Sub.plug t).up (cancelUp (Sub.shift n) (Sub.plug t) (by intro i; simp [Sub.shift, Term.sub, Sub.plug]))

theorem repack {p : Form (n+1)} {Δ : Context (n+1)} (h : Proof Δ p) :
    Proof Δ (Form.ex p).lift := by
  change Proof Δ (.ex (p.sub (Sub.shift n).up))
  apply Proof.exI (var 0)
  have e : (p.sub (Sub.shift n).up).inst (var 0) = p := by
    refine cancelForm p (Sub.shift n).up (Sub.plug (var 0)) ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [Sub.up, Sub.shift, Term.lift, Term.sub, Sub.plug]
  rw [e]
  exact h

theorem mapEx {p q : Form (n+1)} (h : Proof [] (.imp p q)) :
    Proof [] (.imp (.ex p) (.ex q)) := by
  apply Proof.intro
  exact .exE (.here _ _) (repack (h.closed.mp (.here _ _)))

def consT (x y : Term n) := mul (pow (num 2) x) (add (mul (num 2) y) (num 1))

def bundled (w : Term n) (p : Form n) : Form n :=
  .ex (.and (.eq (var 0) w.lift) p.lift)

theorem bundle (w : Term n) {p : Form n} (hp : Proof Γ p) : Proof Γ (bundled w p) := by
  unfold bundled
  apply Proof.exI w
  change Proof Γ (.and (.eq w (w.lift.sub (Sub.plug w))) (p.lift.inst w))
  rw [unplug, restore]
  exact .pair (.refl w) hp

theorem unbundle (w : Term n) {p : Form n} (hp : Proof Γ (bundled w p)) : Proof Γ p :=
  .exE hp (.snd (.here _ _))

def close : {k : Nat} → Form k → Form 0
  | 0, p => p
  | k+1, p => close (k:=k) (.all p)

theorem closeProof {p : Form n} (h : Proof [] p) : PA (close p) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [close]
    exact ih (Proof.gen (Γ := []) h)

end LTF.D.Internal
