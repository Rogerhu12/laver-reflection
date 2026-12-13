import LTF.A.Compile
import LTF.A.Complete
import LTF.A.Truth

/-!
# Ground derivations for existential blocks and their truth formula

For arbitrary closed arguments, witnesses in the standard natural numbers
give syntactic derivations by bounded completeness and existential introduction.
The statements comparing derivability of two sentences are metatheorems.
They do not commute an external universal quantifier with PA-provability.
-/

namespace LTF.A
open Laver.Arith (PA Proof Term Form BForm empty push sigma)
variable {n : Nat}

theorem Tm.out_wk (t : Tm n) : t.wk.out = t.out.lift := by
  induction t <;> simp_all [wk, ren, out, Term.lift]

theorem Bd.out_toFm (p : Bd n) : p.toFm.out = p.out.toForm := by
  induction p <;> simp_all [toFm, out, Fm.out, Tm.out, Tm.out_wk, BForm.toForm]

/-- Completeness after arbitrary closed substitution into the shared syntax. -/
def Ground (p : Form n) : Prop :=
  ∀ s : Laver.Arith.Sub n 0, (p.sub s).eval empty → PA (p.sub s)

namespace Ground

theorem bounded (p : BForm n) : Ground p.toForm := fun s => (Outer.verify p s).1

theorem boundedOut (p : Bd n) : Ground p.toFm.out := by
  rw [Bd.out_toFm]
  exact bounded _

theorem eq (t u : Term n) : Ground (.eq t u) := bounded (.eq t u)

theorem conj {p q : Form n} (hp : Ground p) (hq : Ground q) : Ground (.and p q) := by
  intro s h
  change (Form.and (p.sub s) (q.sub s)).eval empty at h
  rw [Form.eval_and] at h
  exact .pair (hp s h.1) (hq s h.2)

theorem ex {p : Form (n+1)} (hp : Ground p) : Ground (.ex p) := by
  intro s h
  change (Form.ex (p.sub s.up)).eval empty at h
  rw [Form.eval_ex] at h
  obtain ⟨x,hx⟩ := h
  change PA (Form.ex (p.sub s.up))
  apply Proof.exI (.num x)
  have h' : ((p.sub s.up).inst (.num x)).eval empty := (Form.eval_inst ..).mpr hx
  rw [Form.inst,Outer.form_comp] at h' ⊢
  exact hp _ h'

theorem exMany (k : Nat) (p : Fm (n+k)) (h : Ground p.out) :
    Ground (Fm.exMany k p).out := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (.ex p) h.ex

theorem block (p : Block n) : Ground p.toFm.out := exMany _ _ (boundedOut p.body)

theorem truthBd (c a : Tm n) : Ground (truthBdG c a).out := by
  rw [truthBdG,Fm.out]
  exact ex (boundedOut (BEval.boundedG (.var 0) c.wk a.wk))

theorem payload (b a z : Tm n) : Ground (payloadG b a z).out := by
  simp only [payloadG,Fm.out]
  exact ex (ex (conj (eq _ _) (conj (boundedOut (dropG z.wk.wk (.var 1) a.wk.wk)) (truthBd (.var 0) z.wk.wk))))

theorem truth (b a : Tm n) : Ground (truthG b a).out := by
  rw [truthG,Fm.out]
  exact ex (payload b.wk a.wk (.var 0))

theorem sharedSigma : Ground sigma := ex (ex (bounded Laver.Arith.matrix))

theorem iff_eval {p : Form n} (hp : Ground p) (s : Laver.Arith.Sub n 0) :
    PA (p.sub s) ↔ p.eval (s.pull empty) := by
  rw [← Form.eval_sub]
  exact ⟨fun h => h.sound empty (by simp [Laver.Arith.Holds]), hp s⟩

end Ground

theorem truthGroundSub (b a : Tm n) (s : Laver.Arith.Sub n 0) :
    PA ((truthG b a).out.sub s) ↔
      trSigma1 (b.eval (s.pull empty)) (a.eval (s.pull empty)) := by
  rw [(Ground.truth b a).iff_eval, Fm.eval_out, truthG_spec_all]

/-- Literal arguments in the shared syntax are substituted at slots 0 and 1. -/
def truthInstance (b a : Nat) : Form 0 :=
  (truthG (.var 0) (.var 1) : Fm 2).out.sub
    (fun i => Fin.cases (motive:=fun _ => Term 0) (.num b) (fun _ => .num a) i)

theorem truthGround_iff (b a : Nat) : PA (truthInstance b a) ↔ trSigma1 b a := by
  rw [truthInstance, truthGroundSub]
  rfl

theorem truthGround (b a : Nat) (h : trSigma1 b a) : PA (truthInstance b a) :=
  (truthGround_iff b a).mpr h

theorem blockGround (p : Block n) (ρ : Env n) :
    PA (p.toFm.out.sub (fun i => .num (ρ i))) ↔ p.toFm.eval ρ := by
  rw [(Ground.block p).iff_eval, Fm.eval_out]
  rfl

/-- Equivalence between two derivation types, including empty assignments. -/
theorem quotationGround (p : Block n) (ρ : Env n) :
    PA (truthInstance p.code ρ.code) ↔ PA (p.toFm.out.sub (fun i => .num (ρ i))) := by
  rw [truthGround_iff, trSigma1_code, blockGround]

theorem substGround {a b : Nat} (hf : formSigma1 b (Code.length a) = true) :
    PA (truthInstance b a) ↔ PA (truthInstance (substCode b a) 0) := by
  obtain ⟨p,rfl⟩ := (formSigma1_iff _ _).mp hf
  have he : Env.code (n:=0) empty = 0 :=
    (Code.length_eq_zero _).mp (Env.length_code empty)
  rw [truthGround_iff, truthGround_iff, substCode_eq, trSigma1_eval]
  have h := trSigma1_code (p.close (readEnv a)) empty
  rw [he, Block.toFm_close, Fm.eval_close] at h
  exact h.symm

/-- Exact numeralwise Σ₁ completeness for the shared two-witness statement. -/
theorem sigmaGround_iff (k : Nat) :
    PA (sigma.inst (.num k)) ↔ ∃ s, 1 ≤ s ∧ 2^k ≤ Laver.period s := by
  rw [Form.inst, Ground.sharedSigma.iff_eval, Laver.Arith.Sub.pull_plug]
  exact Laver.Arith.sigma_correct k

theorem sigmaGround (k s : Nat) (hs : 1 ≤ s) (h : 2^k ≤ Laver.period s) :
    PA (sigma.inst (.num k)) :=
  (sigmaGround_iff k).mpr ⟨s,hs,h⟩

theorem sigmaTruthGround (k : Nat) :
    PA (truthInstance sigmaBlock.code (Code.cons k 0)) ↔ PA (sigma.inst (.num k)) := by
  rw [truthGround_iff, trSigma1_period, sigmaGround_iff]

end LTF.A
