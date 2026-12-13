import LTF.B.Recode.Tickets

/-! Reduce the fixed catalogue to the direct scheme and the five
logical leaf patterns. Both initial records and rigid constants use the
ordinary scan. The offset scheme uses three simultaneous numeral steps. -/
namespace LTF.B.Recode
open Laver.Arith (Term)
open LTF.A.Model
open Internal
open Internal.Replay (startClause direct extra numbers leaf library fixedRules)

variable {M : Type} [Ops M]

def SchemeRows (D : Type) [Ops D] :=
  ∀ {n} (ρ : Fin n → D) (k a b : Term n),
    sat ρ (Horn.prov numeralRules (ticket k a b)) →
      Built (val ρ (packT 0 a (.num embedding.body.code)))

def logicalPlan : Plan → Prop
  | .selfInst .. | .k .. | .s .. | .c .. | .dist .. => True
  | _ => False

def LogicalRows (D : Type) [Ops D] :=
  ∀ {p : Plan} {a : X}, Typed false p a → logicalPlan p →
    ∀ ρ : Fin 9 → D, sat ρ (Horn.prov numeralRules numbers) →
      Built (val ρ (expr Circuit.regs a))

variable [IsPA M]

theorem stableDirect (scheme : SchemeRows M) : StableOn (Evidence (M := M)) (direct embedding) := by
  intro ρ h _
  change Fin 3 → M at ρ
  let a : Term 3 := packT 0 (.var 1) (.num embedding.body.code)
  exact giveRecord ρ (singleT (nodeT 8 [.var 0]) a) a
    (scheme ρ (.var 0) (.var 1) (.var 2) (readTicket ρ (.var 0) (.var 1) (.var 2) h))

theorem stableExtra (scheme : SchemeRows M) : StableOn (Evidence (M := M)) (extra embedding) := by
  intro ρ h _
  change Fin 9 → M at ρ
  have t := readTicket ρ (.var 0) (.var 1) (.var 2) h
  have t₁ := advance ρ _ _ _ t
  have t₂ := advance ρ _ _ _ t₁
  have t₃ := advance ρ _ _ _ t₂
  exact giveRecord ρ (Circuit.schemeT embedding) (expr Circuit.regs (X.two embedding))
    (scheme ρ _ _ _ t₃)

private theorem groundScan (scan : Scan (Built (M := M))) {p : Tape} {a : Fm}
    (h : check .zf p a = true) : Built (num a.code : M) := by
  have ok := (Prf_code TE p a).trans (lift_check embedding h)
  exact scan (Fin.elim0 : Fin 0 → M) (.num (tapeCode p)) (.num a.code) (sound (Raw.scan_num ok) _)

private theorem firstExpr (ρ : Fin 0 → M) (a : X) :
    val ρ ((expr Circuit.regs a).sub (Trace.first machine)) = num (a.eval 1).code := by
  let t : Term 0 := (expr Circuit.regs a).sub (Trace.first machine)
  have h : val ρ t = num (t.eval Laver.Arith.empty) := sound (A.Outer.norm t) ρ
  unfold t at h
  rw [Laver.Arith.Term.eval_sub] at h
  change _ = num ((expr Circuit.regs a).eval (Circuit.state 0)) at h
  rw [expr_eval (Circuit.regs_codes 0)] at h
  exact h

theorem stableStart (scan : Scan (Built (M := M))) (v : Nat) (hv : v ≤ 1) :
    StableOn (Evidence (M := M)) (startClause v) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := X.imp (X.num v) (X.natAt v)
  change Evidence (val ρ ((verified (Circuit.old v) (expr Circuit.regs a)).sub σ))
  rw [sub_verified]
  refine giveRecord ρ _ _ ?_
  rw [firstExpr]
  exact groundScan scan (inv_all 1 v hv)

omit [IsPA M] in
private theorem constantExpr (ρ σ : Fin 9 → M) {a : X} (ha : a.rigid = true) :
    val ρ (expr Circuit.regs a) = val σ (expr Circuit.regs a) := by
  induction a with
  | lit => rfl
  | num => contradiction
  | neg a ih =>
    change pair (num 2) (pair (val ρ (expr Circuit.regs a)) (num 0)) =
      pair (num 2) (pair (val σ (expr Circuit.regs a)) (num 0))
    rw [ih ha]
  | imp a b i j =>
    rw [X.rigid, Bool.and_eq_true] at ha
    change arrow (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)) =
      arrow (val σ (expr Circuit.regs a)) (val σ (expr Circuit.regs b))
    rw [i ha.1,j ha.2]
  | all x a ih =>
    change universal (num x) (val ρ (expr Circuit.regs a)) =
      universal (num x) (val σ (expr Circuit.regs a))
    rw [ih ha]

theorem stableConst (scan : Scan (Built (M := M))) {p : Tape} {a : X}
    (hc : check .zf p (a.eval 0) = true) (ha : a.rigid = true) :
    StableOn (Evidence (M := M)) (leaf (.const p) a) := by
  intro ρ _ _
  change Fin 9 → M at ρ
  refine giveRecord ρ (emit Circuit.regs (.const p)) (expr Circuit.regs a) ?_
  have f := firstExpr (M := M) Fin.elim0 a
  rw [val_sub,X.frozen ha] at f
  have eq := constantExpr ρ (fun i => val Fin.elim0 (Trace.first machine i)) ha
  rw [eq,f]
  exact groundScan scan hc

theorem stableLeaf (logical : LogicalRows M) {p : Plan} {a : X}
    (ht : Typed false p a) (hl : logicalPlan p) :
    StableOn (Evidence (M := M)) (leaf p a) := by
  intro ρ h _
  change Fin 9 → M at ρ
  exact giveRecord ρ (emit Circuit.regs p) (expr Circuit.regs a)
    (logical ht hl ρ (readTicket ρ (.var 0) (.var 1) (.var 2) h))

private theorem stableLibrary (scan : Scan (Built (M := M))) (logical : LogicalRows M)
    {u : Bool} {p : Plan} {a : X} (ht : Typed u p a) :
    ∀ c ∈ library p a, StableOn (Evidence (M := M)) c := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro c hc
    rw [library,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact stableMP
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro c hc
    rw [library,List.mem_cons] at hc
    rcases hc with rfl|h
    · exact stableGen x
    · exact i _ h
  | const hc ha => simpa only [library,List.forall_mem_singleton] using stableConst scan hc ha
  | selfInst v a =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.selfInst v a) trivial
  | k a b =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.k a b) trivial
  | s a b c =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.s a b c) trivial
  | c a b =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.c a b) trivial
  | dist x a b h =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.dist x a b h) trivial

theorem stableFixed (scan : Scan (Built (M := M))) (scheme : SchemeRows M)
    (logical : LogicalRows M) (c : Clause) (hc : c ∈ fixedRules) :
    StableOn (Evidence (M := M)) c := by
  simp only [fixedRules,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact stableDirect scheme
  · exact stableSeed
  · exact stableStep
  · exact stableStart scan 0 (by decide)
  · exact stableStart scan 1 (by decide)
  · exact stableExtra scheme
  · exact stableMP
  · exact stableLibrary scan logical (stepBlock 0 (by decide)).typed _ h
  · exact stableLibrary scan logical (stepBlock 1 (by decide)).typed _ h
  · exact stableLibrary scan logical (condBlock embedding sigmaHat).typed _ h

theorem fixedInput (ordinary : OrdinaryInput)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeRows D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D) : FixedInput :=
  fun D _ _ => ⟨Evidence,definableEvidence,evidenceZero,
    stableFixed (ordinary D) (scheme D) (logical D),readEvidence⟩

theorem icOfLocal (ordinary : OrdinaryInput)
    (scheme : ∀ (D : Type) [Ops D] [IsPA D], SchemeRows D)
    (logical : ∀ (D : Type) [Ops D] [IsPA D], LogicalRows D)
    (bridge : TranslationInput) :
    LTF.I.Direct.Recode I.Direct.implementation I.Direct.independent :=
  ic ordinary (fixedInput ordinary scheme logical) bridge

end LTF.B.Recode
