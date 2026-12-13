import LTF.D.Checker

/-! One coded trial is independent of the instance. Insert the unused
slots under the realization and length binders without specializing either. -/
namespace LTF.D.Internal.Supply

open Laver.Arith

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {n : Nat} {Γ : Context n}

/-- Add an unused slot outside the two live ones. -/
def pad (p : Form (n+2)) : Form (n+3) := p.sub (Sub.shift n).up.up

def trial3 : Form 3 := pad (n := 0) trial
def trial4 : Form 4 := trial3.sub (Sub.shift 0).up.up.up
def trial5 : Form 5 := trial4.sub (Sub.shift 0).up.up.up.up

def raw : Form 0 := .imp ltSentence (.all (.ex source))
def supply : Form 0 := .imp ltSentence (.all (.ex trial))
def supply3 : Form 0 := .imp ltSentence (.all (.all (.ex trial3)))
def supply5 : Form 0 := .imp ltSentence (.all (.all (.all (.all (.ex trial5)))))

theorem vacuous {p : Form n} (h : Proof Γ p) : Proof Γ (.all p.lift) := by
  have k : Proof Γ (.imp p (.all p.lift)) := .intro (.gen (.here _ _))
  exact k.mp h

theorem projectAll : PA (.imp (.all (.ex source)) (.all (.ex trial))) := by
  apply Proof.intro
  apply Proof.gen
  exact (mapEx localProjection).closed.mp (Proof.here (.all (.ex source)) []).fresh

theorem projectSupply : PA (.imp raw supply) := by
  have h := Proof.here raw []
  exact .intro (h.chain projectAll.closed)

/-- Insert the single packed-instance slot used by Window. -/
theorem forWindow : PA (.imp supply supply3) := by
  apply Proof.intro
  apply Proof.intro
  have k := ((Proof.here supply []).more ltSentence).mp (.here _ _)
  exact vacuous k

/-- Insert the three independent slots used by Triple. -/
theorem forTriple : PA (.imp supply supply5) := by
  apply Proof.intro
  apply Proof.intro
  have k := ((Proof.here supply []).more ltSentence).mp (.here _ _)
  exact vacuous (vacuous (vacuous k))

theorem rawWindow : PA (.imp raw supply3) := projectSupply.chain forWindow
theorem rawTriple : PA (.imp raw supply5) := projectSupply.chain forTriple

theorem pad_eval (p : Form (n+2)) (ρ : Env n) (z k u : Nat) :
    (pad p).eval (push z (push k (push u ρ))) ↔ p.eval (push z (push k ρ)) := by
  rw [pad, Form.eval_sub, Sub.pull_up, Sub.pull_up, Sub.pull_shift]

theorem trial5_eval (z k b a d : Nat) :
    trial5.eval (push z (push k (push d (push a (push b empty))))) ↔
    trial.eval (push z (push k empty)) := by
  rw [trial5, Form.eval_sub, Sub.pull_up, Sub.pull_up, Sub.pull_up, Sub.pull_up,
    Sub.pull_shift, trial4, Form.eval_sub, Sub.pull_up, Sub.pull_up, Sub.pull_up,
    Sub.pull_shift, trial3, pad_eval]

theorem supply_eval :
    supply.eval empty ↔
      (Laver.LT → ∀ k, ∃ z, trial.eval (push z (push k empty))) := by
  rw [supply, Form.eval, ltSentence_correct, Form.eval]
  simp only [Form.eval_ex]

end LTF.D.Internal.Supply
