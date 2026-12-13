import LTF.B.Circuit
import LTF.B.TracePA
import LTF.B.TraceEval

/-!
# The graph of the generated proof and conclusion

The graph has three inputs, the argument, proof code and conclusion code.
At a successor it existentially quantifies the predecessor and the nine
coordinates of a reachable state. Both outputs are terms in this same state.
The PA derivation of totality does not use any interpretation in ℕ.
-/
namespace LTF.B.Internal
open Laver.Arith

def machine : Machine 9 := ⟨Circuit.initial, Circuit.step⟩

theorem machine_run (k : Nat) : machine.run k = Circuit.state k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.run, ih]
    exact Circuit.eval_step k

variable {n m : Nat} {Γ : Context n}

namespace Output
variable (c : UpperInput)

/-- Open matrix under the state binders. -/
def atState (j r q : Term n) (v : Vec 9 n) : Form n :=
  .and (Trace.reach machine j v) (.and
    (.eq r ((Circuit.output c).tape.sub v))
    (.eq q ((Circuit.output c).out.sub v)))

theorem sub_atState (σ : Sub n m) (j r q : Term n) (v : Vec 9 n) :
    (atState c j r q v).sub σ =
      atState c (j.sub σ) (r.sub σ) (q.sub σ) (VSub σ v) := by
  simp only [atState, Form.and, Form.sub, Trace.sub_reach, seqTerm]
  rfl

def atZero (k r q : Term n) : Form n :=
  .and (.eq k (.num 0)) (.and (.eq r (.num (d c 0))) (.eq q (.num (sigmaCode 0))))

def atSucc (k r q j : Term n) : Form n :=
  .and (.eq k (next j))
    (bind true n 9 (atState c (upN 9 j) (upN 9 r) (upN 9 q) (slots n 9)))

theorem sub_atSucc (σ : Sub n m) (k r q j : Term n) :
    (atSucc c k r q j).sub σ =
      atSucc c (k.sub σ) (r.sub σ) (q.sub σ) (j.sub σ) := by
  simp only [atSucc, Form.and, Form.sub, next, Term.sub, bind_sub, sub_atState,
    upper_sub, slot_sub]

theorem sub_atZero (σ : Sub n m) (k r q : Term n) :
    (atZero c k r q).sub σ = atZero c (k.sub σ) (r.sub σ) (q.sub σ) := rfl

end Output

open Output

/-- Disjunction is expressed as ¬A → B. -/
def outputGraph (c : UpperInput) {n : Nat} (k d q : Term n) : Form n :=
  .imp (.neg (atZero c k d q)) (.ex (atSucc c k.lift d.lift q.lift (.var 0)))

theorem sub_outputGraph (c : UpperInput) (σ : Sub n m) (k r q : Term n) :
    (outputGraph c k r q).sub σ = outputGraph c (k.sub σ) (r.sub σ) (q.sub σ) := by
  simp only [outputGraph, Form.ex, Form.sub, sub_atZero, sub_atSucc, up_term]
  rfl

namespace Output
variable (c : UpperInput)

def conclusion (k r : Term n) : Form n := .ex (outputGraph c k.lift r.lift (.var 0))

def existsPair (k : Term n) : Form n := .ex (conclusion c k.lift (.var 0))

theorem sub_conclusion (σ : Sub n m) (k r : Term n) :
    (conclusion c k r).sub σ = conclusion c (k.sub σ) (r.sub σ) := by
  simp only [conclusion, Form.ex, Form.sub, sub_outputGraph, up_term]
  rfl

theorem sub_existsPair (σ : Sub n m) (k : Term n) :
    (existsPair c k).sub σ = existsPair c (k.sub σ) := by
  simp only [existsPair, Form.ex, Form.sub, sub_conclusion, up_term]
  rfl

theorem pair_intro (k r q : Term n) (h : Proof Γ (outputGraph c k r q)) :
    Proof Γ (existsPair c k) := by
  refine Proof.exI r ?_
  rw [Form.inst, sub_conclusion, plug_term]
  change Proof Γ (conclusion c k r)
  refine Proof.exI q ?_
  rw [Form.inst, sub_outputGraph, plug_term, plug_term]
  exact h

theorem left {A B : Form n} (ha : Proof Γ A) : Proof Γ (.imp (.neg A) B) :=
  .intro (.reductio ((ha.more (.neg A)).more (.neg B)) ((Proof.here (.neg A) Γ).more _))

theorem base : Proof Γ (existsPair c (.num 0)) :=
  pair_intro c _ (.num (d c 0)) (.num (sigmaCode 0))
    (left (.pair (.refl _) (.pair (.refl _) (.refl _))))

theorem graph_step (j : Term n) (v : Vec 9 n) (h : Proof Γ (Trace.reach machine j v)) :
    Proof Γ (outputGraph c (next j) ((Circuit.output c).tape.sub v)
      ((Circuit.output c).out.sub v)) := by
  let r := (Circuit.output c).tape.sub v
  let q := (Circuit.output c).out.sub v
  have h₁ : Proof Γ (atState c j r q v) := .pair h (.pair (.refl _) (.refl _))
  have inst := exGive (Γ := Γ) (ids n) v
    (atState c (upN 9 j) (upN 9 r) (upN 9 q) (slots n 9))
  rw [formIds, sub_atState, upper_join, upper_join, upper_join, slot_join, tId, tId, tId] at inst
  have h₂ : Proof Γ (atSucc c (next j) r q j) := .pair (.refl _) (inst h₁)
  refine .intro (Proof.exI j ?_)
  rw [Form.inst, sub_atSucc, plug_term, plug_term, plug_term]
  exact h₂.more _

theorem step (j : Term n)
    (h : Proof Γ ((Trace.graph machine).someV j)) :
    Proof Γ (existsPair c (next j)) := by
  refine (Trace.graph machine).elimV j _ ?_ h
  intro m s v
  rw [sub_existsPair]
  exact pair_intro c _ _ _ (graph_step c (j.sub s) v (.here _ _))

end Output

/-- PA proves existence of both fields uniformly. The successor case
uses the trace totality derivation at its predecessor. -/
theorem output_total (c : UpperInput) :
    PA (.all (.ex (.ex (outputGraph c (.var 2) (.var 1) (.var 0))))) := by
  let f := existsPair c (n := 1) (.var 0)
  change PA (.all f)
  refine .mp (.mp (.base (.induction f)) ?_) (.gen (.intro ?_))
  · unfold f
    rw [Form.inst, sub_existsPair]
    exact Output.base c
  · unfold f
    rw [sub_existsPair]
    have h : Proof (n := 1) [] ((Trace.graph machine).someV (.var 0)) :=
      (Trace.total machine).fresh
    exact Output.step c (.var 0) h.closed

namespace Output
variable (c : UpperInput)

theorem atSucc_eval (ρ : Env n) (k r q j : Term n) :
    (atSucc c k r q j).eval ρ ↔ k.eval ρ = j.eval ρ + 1 ∧
      r.eval ρ = d c (j.eval ρ + 1) ∧ q.eval ρ = sigmaCode (j.eval ρ + 1) := by
  rw [atSucc, Form.eval_and, eval_bind_ex]
  refine and_congr_right fun _ => ?_
  simp only [atState, Form.eval_and, Trace.reach_eval, eval_upN, Form.eval,
    Term.eval_sub, eval_slots]
  have hs (v : Env 9) :
      (fun i => (slots n 9 i).eval (pushV ρ 9 v)) = v := eval_slots ρ v
  simp only [hs, machine_run]
  constructor
  · rintro ⟨v, rfl, h⟩
    rw [Circuit.eval_output, Circuit.eval_out] at h
    exact h
  · intro h
    refine ⟨_, rfl, ?_⟩
    rw [Circuit.eval_output, Circuit.eval_out]
    exact h

private theorem zero_equations (ρ : Env n) (k r q : Term n) (a b : Nat) :
    (Form.and (.eq k (.num 0)) (.and (.eq r (.num a)) (.eq q (.num b)))).eval ρ ↔
      k.eval ρ = 0 ∧ r.eval ρ = a ∧ q.eval ρ = b := by
  rw [Form.eval_and, Form.eval_and]
  rfl

private theorem atZero_eval (ρ : Env n) (k r q : Term n) :
    (atZero c k r q).eval ρ ↔
      k.eval ρ = 0 ∧ r.eval ρ = d c 0 ∧ q.eval ρ = sigmaCode 0 :=
  zero_equations ρ k r q _ _

private theorem split_input (f g : Nat → Nat) (k r q : Nat) :
    (¬ (k = 0 ∧ r = f 0 ∧ q = g 0) →
    ∃ j, k = j+1 ∧ r = f (j+1) ∧ q = g (j+1)) ↔ r = f k ∧ q = g k := by
  cases k <;> simp

end Output

/-- Exact interpretation of the arithmetic graph in the standard model. -/
theorem output_eval (c : UpperInput) (ρ : Env n) (k r q : Term n) :
    (outputGraph c k r q).eval ρ ↔
      r.eval ρ = d c (k.eval ρ) ∧ q.eval ρ = sigmaCode (k.eval ρ) := by
  rw [outputGraph, Form.eval, Form.eval, Form.eval_ex]
  rw [atZero_eval]
  simp only [atSucc_eval, Term.eval_lift]
  change (¬ (k.eval ρ = 0 ∧ r.eval ρ = d c 0 ∧ q.eval ρ = sigmaCode 0) →
    ∃ j, k.eval ρ = j+1 ∧ r.eval ρ = d c (j+1) ∧ q.eval ρ = sigmaCode (j+1)) ↔ _
  exact split_input (d c) sigmaCode _ _ _

theorem output_checked (c : UpperInput) (ρ : Env n) (k r q : Term n)
    (h : (outputGraph c k r q).eval ρ) :
    Prf_TE (r.eval ρ) (q.eval ρ) = true := by
  obtain ⟨hr, hq⟩ := (output_eval c ρ k r q).mp h
  rw [hr, hq]
  exact generator_nat c _

end LTF.B.Internal
