import LTF.A.Reflection

/-!
# Specialization of uniform witness bounds in PA

This module consumes a PA derivation of a window. No bound or existence
of such windows is assumed by the calculus. The lower threshold k₀ is a
fresh object variable. First take k = k₀, then take either x = k₀ or x = 0.
The payload version allows the extra restriction on the witness to depend
on all of z, x, k, k₀ and the original parameters.
-/
namespace LTF.A.Outer
open Laver.Arith (Term Form Context Proof next push raiseCtx)

variable {n m : Nat} {Γ : Context n}

/-- Under the binders, slots 0,1,2 are x,k,k₀ in that order.
The abbreviation for u ≤ v is u < S(v). -/
def windowOf (p : Form (n+3)) : Form n :=
  .ex (.and (.lt (.num 0) (.var 0))
    (.all (.imp (.lt (.var 1) (next (.var 0)))
      (.all (.imp (.lt (.var 0) (next (.var 1))) p)))))

def window (r : Form n) : Form n := windowOf r.lift.lift.lift

theorem windowOf_spec (ρ : Laver.Arith.Env n) (p : Form (n+3)) :
    (windowOf p).eval ρ ↔ ∃ k₀, 0 < k₀ ∧ ∀ k, k₀ ≤ k → ∀ x, x ≤ k →
      p.eval (push x (push k (push k₀ ρ))) := by
  simp only [windowOf, Form.eval_ex, Form.eval_and, Form.eval, next, Term.eval, Nat.lt_succ_iff]
  rfl

theorem windowOf_sub (p : Form (n+3)) (s : Args n m) :
    (windowOf p).sub s = windowOf (p.sub s.up.up.up) := by
  simp only [windowOf, Form.ex, Form.and, Form.sub, Term.sub, next]
  rfl

theorem window_sub (r : Form n) (s : Args n m) :
    (window r).sub s = window (r.sub s) := by
  simp only [window, windowOf_sub, form_lift_sub]

namespace Diagonal

/-- Keep k₀ free after substituting it for k and the chosen term for x. -/
def sample (p : Form (n+3)) (x : Term (n+1)) : Form (n+1) :=
  (p.sub (Laver.Arith.Sub.plug (.var (0 : Fin (n+1)))).up).inst x

theorem sample_lift (r : Form n) (x : Term (n+1)) :
    sample r.lift.lift.lift x = r.lift := by
  rw [sample, form_lift_sub, lift_inst]
  exact lift_inst ..

/-- Keep the positive threshold and the actual specialized formula,
even when that formula depends on x,k and k₀. -/
theorem slice {p : Form (n+3)} (h : Proof Γ (windowOf p)) (x : Term (n+1))
    (hx : Proof (raiseCtx Γ) (.lt x (next (.var 0)))) :
    Proof Γ (.ex (.and (.lt (.num 0) (.var 0)) (sample p x))) := by
  apply Proof.exE h
  let A : Form (n+1) := .and (.lt (.num 0) (.var 0))
    (.all (.imp (.lt (.var 1) (next (.var 0)))
      (.all (.imp (.lt (.var 0) (next (.var 1))) p))))
  let k₀ : Term (n+1) := .var 0
  have ha := Proof.here A (raiseCtx Γ)
  have atK := Proof.mp (ha.snd.spec k₀) (ltSelf k₀)
  have atX : Proof (A :: raiseCtx Γ) (sample p x) :=
    .mp (atK.spec x) (hx.more A)
  apply Proof.exI (.var 0)
  rw [open_up]
  exact .pair ha.fst atX

theorem project {r : Form n} (h : Proof Γ (window r)) (x : Term (n+1))
    (hx : Proof (raiseCtx Γ) (.lt x (next (.var 0)))) : Proof Γ r := by
  have z := slice (p := r.lift.lift.lift) h x hx
  rw [sample_lift] at z
  exact .exE z (.snd (.here _ _))

end Diagonal

theorem window_diagonal {r : Form n} (h : Proof Γ (window r)) : Proof Γ r :=
  Diagonal.project h (.var 0) (ltSelf _)

theorem window_zero {r : Form n} (h : Proof Γ (window r)) : Proof Γ r :=
  Diagonal.project h (.num 0) (zeroLtSucc _)

/-- A strengthened instance. The condition in slot z can impose bounds
on decoded components while retaining the witness of the full matrix. -/
def payloadWindow (b a : Term n) (guard : Form (n+4)) : Form n :=
  windowOf (.ex (.and guard (payload b.lift.lift.lift.lift a.lift.lift.lift.lift (.var 0))))

theorem payloadWindow_sub (b a : Term n) (guard : Form (n+4)) (s : Args n m) :
    (payloadWindow b a guard).sub s =
      payloadWindow (b.sub s) (a.sub s) (guard.sub s.up.up.up.up) := by
  simp only [payloadWindow, windowOf_sub, Form.ex, Form.and, Form.sub, payload_sub,
    lift_sub, Term.sub]
  rfl

theorem payloadWindow_spec (ρ : Laver.Arith.Env n) (b a : Term n) (guard : Form (n+4)) :
    (payloadWindow b a guard).eval ρ ↔ ∃ k₀, 0 < k₀ ∧ ∀ k, k₀ ≤ k → ∀ x, x ≤ k →
      ∃ z, guard.eval (push z (push x (push k (push k₀ ρ)))) ∧ Witness (b.eval ρ) (a.eval ρ) z := by
  simp only [payloadWindow, windowOf_spec, Form.eval_ex, Form.eval_and,
    payload_spec, Term.eval_lift, Term.eval]
  rfl

namespace Diagonal

theorem project_payload {b a : Term n} {guard : Form (n+4)}
    (h : Proof Γ (payloadWindow b a guard)) (x : Term (n+1))
    (hx : Proof (raiseCtx Γ) (.lt x (next (.var 0)))) : Proof Γ (truth b a) := by
  unfold payloadWindow at h
  have d := slice h x hx
  simp only [sample, Form.inst, Form.ex, Form.and, Form.sub, payload_sub, lift_sub,
    lift_plug] at d
  let g := (guard.sub (Laver.Arith.Sub.plug (.var (0 : Fin (n+1)))).up.up).sub
    (Laver.Arith.Sub.plug x).up
  let Q : Form (n+2) := .and g (payload b.lift.lift a.lift.lift (.var 0))
  let P : Form (n+1) := .and (.lt (.num 0) (.var 0)) (.ex Q)
  have hd : Proof Γ (.ex P) := d
  apply Proof.exE hd
  apply Proof.exE (Proof.here P (raiseCtx Γ)).snd
  simp only [Form.lift, truth_sub, term_shift]
  exact payload_intro (z := .var 0) (.snd (.here _ _))

end Diagonal

theorem payloadWindow_diagonal {b a : Term n} {guard : Form (n+4)}
    (h : Proof Γ (payloadWindow b a guard)) : Proof Γ (truth b a) :=
  Diagonal.project_payload h (.var 0) (ltSelf _)

theorem payloadWindow_zero {b a : Term n} {guard : Form (n+4)}
    (h : Proof Γ (payloadWindow b a guard)) : Proof Γ (truth b a) :=
  Diagonal.project_payload h (.num 0) (zeroLtSucc _)

end LTF.A.Outer
