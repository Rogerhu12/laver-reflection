import LTF.B.Horn
import LTF.B.TraceEval

namespace LTF.B.Internal.Horn

open Laver.Arith
variable {n : Nat}

/-- A semantic invariant for a single rule, at all assignments to its slots. -/
def Sound (P : Nat → Prop) (C : Clause) : Prop :=
  ∀ ρ : Env C.arity, P (C.lhs.eval ρ) → P (C.rhs.eval ρ) → P (C.head.eval ρ)

def Enabled (s x : Nat) (C : Clause) : Prop :=
  ∀ ρ : Env C.arity, x = C.head.eval ρ →
    s.testBit (C.lhs.eval ρ) = true → s.testBit (C.rhs.eval ρ) = true → s.testBit x = true

/-- Only the conclusion is bounded in the universal test. -/
def ClosedAt (cs : List Clause) (b s : Nat) : Prop :=
  s.testBit 0 = true ∧ ∀ x, x ≤ b → ∀ C ∈ cs, Enabled s x C

theorem clause_eval (ρ : Env n) (C : Clause) (s x : Term n) :
    (clause C s x).eval ρ ↔ Enabled (s.eval ρ) (x.eval ρ) C := by
  simp only [clause, eval_bind_all, action, Form.eval, bit_eval, Term.eval_sub,
    eval_slots, eval_upN, Enabled]

theorem rules_eval (ρ : Env n) (cs : List Clause) (s x : Term n) :
    (rules s x cs).eval ρ ↔ ∀ C ∈ cs, Enabled (s.eval ρ) (x.eval ρ) C := by
  induction cs with
  | nil => simp [rules, Form.eval]
  | cons a cs ih =>
    rw [rules, Form.eval_and, clause_eval, ih]
    constructor
    · rintro ⟨ha,hcs⟩ C hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact hcs _ hc
    · intro h
      exact ⟨h a (by simp), fun C hc => h C (List.mem_cons_of_mem _ hc)⟩

theorem closed_eval (ρ : Env n) (cs : List Clause) (b s : Term n) :
    (closed cs b s).eval ρ ↔ ClosedAt cs (b.eval ρ) (s.eval ρ) := by
  simp only [closed, Form.eval_and, Form.eval, bit_eval, rules_eval, le_eval, Term.eval,
    Term.eval_lift]
  rfl

theorem force_eval (ρ : Env n) (cs : List Clause) (b a : Term n) :
    (force cs b a).eval ρ ↔ ∀ s, ClosedAt cs (b.eval ρ) s → s.testBit (a.eval ρ) = true := by
  simp only [force, Form.eval, closed_eval, bit_eval, Term.eval, Term.eval_lift]
  rfl

theorem prov_eval (ρ : Env n) (cs : List Clause) (a : Term n) :
    (prov cs a).eval ρ ↔ ∃ b, ∀ s, ClosedAt cs b s → s.testBit (a.eval ρ) = true := by
  simp only [prov, Form.eval_ex, force_eval, Term.eval, Term.eval_lift]
  rfl

/-- Finite comprehension is used here in the metatheory only. -/
theorem finite_bits (P : Nat → Prop) (k : Nat) :
    ∃ s : Nat, ∀ i, s.testBit i = true ↔ i ≤ k ∧ P i := by
  classical
  refine ⟨encodeBits ((List.range (k+1)).filter fun i => decide (P i)), ?_⟩
  intro i
  simp only [encodeBits_spec, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

/-- Any invariant containing the empty premise and stable under all rules
contains every conclusion passing the arithmetic verifier. -/
theorem prov_sound {cs : List Clause} {P : Nat → Prop}
    (h0 : P 0) (h : ∀ C ∈ cs, Sound P C) {n : Nat}
    (ρ : Env n) (u : Term n) (a : (prov cs u).eval ρ) : P (u.eval ρ) := by
  obtain ⟨b,ha⟩ := (prov_eval ρ cs u).mp a
  obtain ⟨s,hs⟩ := finite_bits P (max b (u.eval ρ))
  have hc : ClosedAt cs b s := by
    refine ⟨(hs 0).mpr ⟨Nat.zero_le _,h0⟩, ?_⟩
    intro x hx C hC σ he hl hr
    apply (hs x).mpr
    refine ⟨Nat.le_trans hx (Nat.le_max_left ..), ?_⟩
    rw [he]
    exact h C hC σ ((hs _).mp hl).2 ((hs _).mp hr).2
  exact ((hs _).mp (ha s hc)).2

/-- Ordinary finite derivations in the two-premise Horn system. -/
inductive Derivation (cs : List Clause) : Nat → Prop where
  | zero : Derivation cs 0
  | applyRule {C : Clause} (hC : C ∈ cs) (σ : Env C.arity)
      (left : Derivation cs (C.lhs.eval σ)) (right : Derivation cs (C.rhs.eval σ)) :
      Derivation cs (C.head.eval σ)

theorem ClosedAt.restrict {cs : List Clause} {b d s : Nat}
    (hc : ClosedAt cs b s) (h : d ≤ b) : ClosedAt cs d s :=
  ⟨hc.1,fun x hx => hc.2 x (Nat.le_trans hx h)⟩

theorem Derivation.bounded {cs : List Clause} {k : Nat} (h : Derivation cs k) :
    ∃ b, ∀ s, ClosedAt cs b s → s.testBit k = true := by
  induction h with
  | zero => exact ⟨0, fun _ h => h.1⟩
  | @applyRule C hc σ _ _ ih jh =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨r,hr⟩ := jh
    refine ⟨max (C.head.eval σ) (max l r), ?_⟩
    intro s hs
    exact hs.2 _ (Nat.le_max_left ..) C hc σ rfl
      (hl s (hs.restrict (by omega))) (hr s (hs.restrict (by omega)))

/-- Exact standard semantics of the coded least-closure test. -/
theorem prov_iff_derivation (ρ : Env n) (cs : List Clause) (u : Term n) :
    (prov cs u).eval ρ ↔ Derivation cs (u.eval ρ) := by
  constructor
  · exact prov_sound (P := Derivation cs) .zero
      (fun _ hc σ hl hr => .applyRule hc σ hl hr) ρ u
  · exact fun h => (prov_eval ρ cs u).mpr h.bounded

end LTF.B.Internal.Horn
