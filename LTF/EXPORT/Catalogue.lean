import LTF.EXPORT.LogicalTickets
import LTF.I.Upper

/-! Compile the fixed generator catalogue into actual independent proof
rows. Only finite pure-ZF tapes are compiled at ground level; the varying
index is handled by the original PA trace and its Horn invariant. -/
namespace LTF.EXPORT.Catalogue
open Laver.Arith (Term)
open LTF.A.Model
open LTF.B
open LTF.B.Internal
open LTF.B.Internal.Replay (startClause leaf library)
open LTF.B.Recode

/-- Compilation of an actual finite pure-ZF tape. This interface does not
assume the unrestricted internal raw verification theorem. -/
def GroundRows (D : Type) [Ops D] : Prop :=
  ∀ {p : Tape} {a : Fm}, check .zf p a = true → Built (num a.code : D)

variable {M : Type} [Ops M] [IsPA M]

private theorem closedValue (ρ : Fin 0 → M) (t : Term 0) :
    val ρ t = num (t.eval Laver.Arith.empty) :=
  sound (A.Outer.norm t) ρ

/-- Evaluate one constructor without normalizing a formula code. -/
private theorem packInModel (x : Nat) (a b : Fm) :
    (num (pack x a b).code : M) =
      Logical.packCode (num x) (num a.code) (num b.code) := by
  simp only [pack,Logical.codeNot,Logical.codeAll,Logical.codeArrow,
    Logical.packCode]

private theorem nextLeftValue (k : Nat) :
    val (Fin.elim0 : Fin 0 → M) (nextLeft (.num (nm k 1).code)) =
      num (nm (k+1) 0).code := by
  rw [nextLeft,Logical.valPack]
  have e : nm (k+1) 0 = pack 1 (nm k 1) (succAt 1 0) := rfl
  rw [e,packInModel]
  rfl

private theorem nextRightValue (k : Nat) :
    val (Fin.elim0 : Fin 0 → M) (nextRight (.num (nm k 0).code)) =
      num (nm (k+1) 1).code := by
  rw [nextRight,Logical.valPack]
  have e : nm (k+1) 1 = pack 0 (nm k 0) (succAt 0 1) := rfl
  rw [e,packInModel]
  rfl

/-- For a fixed finite index the PA numeral rules are interpreted in the
arbitrary ambient model. Every code equality is structural. -/
private theorem literalTicket (k : Nat) :
    sat (Fin.elim0 : Fin 0 → M)
      (Horn.prov numeralRules (ticket (.num k)
        (.num (nm k 0).code) (.num (nm k 1).code))) := by
  induction k with
  | zero => exact sound (seedNum_rule (cs := numeralRules) (.head _)) _
  | succ k ih =>
    have h := Recode.advance (Fin.elim0 : Fin 0 → M)
      (.num k) (.num (nm k 0).code) (.num (nm k 1).code) ih
    have eqn :
        val (Fin.elim0 : Fin 0 → M)
          (ticket (Laver.Arith.next (.num k))
            (nextLeft (.num (nm k 1).code)) (nextRight (.num (nm k 0).code))) =
        val Fin.elim0 (ticket (.num (k+1))
          (.num (nm (k+1) 0).code) (.num (nm (k+1) 1).code)) := by
      change HeadCheck.three 1 (S (num k))
          (val Fin.elim0 (nextLeft (.num (nm k 1).code)))
          (val Fin.elim0 (nextRight (.num (nm k 0).code))) =
        HeadCheck.three 1 (num (k+1)) (num (nm (k+1) 0).code) (num (nm (k+1) 1).code)
      rw [nextLeftValue,nextRightValue]
      exact congrArg (fun i : M => HeadCheck.three 1 i
        (num (nm (k+1) 0).code) (num (nm (k+1) 1).code)) (num_add k 1).symm
    apply (ticketAt Fin.elim0 _).mpr
    rw [← eqn]
    exact (ticketAt Fin.elim0 _).mp h

private theorem packedValue (e : Unary) (k : Nat) :
    val (Fin.elim0 : Fin 0 → M)
      (packT 0 (.num (nm k 0).code) (.num e.body.code)) =
      num (instanceAt e k).code := by
  rw [closedValue,eval_packT]
  rfl

theorem zeroBuilt (c : UpperInput) (ground : GroundRows M)
    (scheme : SchemeRows M) : Built (num (instanceAt sigmaHat 0).code : M) := by
  have ax := scheme (Fin.elim0 : Fin 0 → M) (.num 2)
    (.num (nm 2 0).code) (.num (nm 2 1).code) (literalTicket 2)
  rw [packedValue] at ax
  have reduce := ground (reduction_correct c 0)
  rw [Logical.codeArrow] at reduce
  exact builtMP reduce ax

theorem stableZero (c : UpperInput) (ground : GroundRows M)
    (scheme : SchemeRows M) :
    StableOn (Evidence (M := M)) (Replay.zeroClause c) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  exact giveRecord ρ (Circuit.zero c) (.num (instanceAt sigmaHat 0).code)
    (zeroBuilt c ground scheme)

private theorem firstExpr (ρ : Fin 0 → M) (a : X) :
    val ρ ((expr Circuit.regs a).sub (Trace.first machine)) = num (a.eval 1).code := by
  let t : Term 0 := (expr Circuit.regs a).sub (Trace.first machine)
  have h : val ρ t = num (t.eval Laver.Arith.empty) := closedValue ρ t
  unfold t at h
  rw [Laver.Arith.Term.eval_sub] at h
  change _ = num ((expr Circuit.regs a).eval (Circuit.state 0)) at h
  rw [expr_eval (Circuit.regs_codes 0)] at h
  exact h

theorem stableStart (ground : GroundRows M) (v : Nat) (hv : v ≤ 1) :
    StableOn (Evidence (M := M)) (startClause v) := by
  intro ρ _ _
  change Fin 0 → M at ρ
  let σ : Laver.Arith.Sub 9 0 := Trace.first machine
  let a := X.imp (X.num v) (X.natAt v)
  change Evidence (val ρ ((verified (Circuit.old v) (expr Circuit.regs a)).sub σ))
  rw [sub_verified]
  refine giveRecord ρ _ _ ?_
  rw [firstExpr]
  exact ground (inv_all 1 v hv)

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
    rw [X.rigid,Bool.and_eq_true] at ha
    change arrow (val ρ (expr Circuit.regs a)) (val ρ (expr Circuit.regs b)) =
      arrow (val σ (expr Circuit.regs a)) (val σ (expr Circuit.regs b))
    rw [i ha.1,j ha.2]
  | all x a ih =>
    change universal (num x) (val ρ (expr Circuit.regs a)) =
      universal (num x) (val σ (expr Circuit.regs a))
    rw [ih ha]

theorem stableConst (ground : GroundRows M) {p : Tape} {a : X}
    (hc : check .zf p (a.eval 0) = true) (ha : a.rigid = true) :
    StableOn (Evidence (M := M)) (leaf (.const p) a) := by
  intro ρ _ _
  change Fin 9 → M at ρ
  refine giveRecord ρ (emit Circuit.regs (.const p)) (expr Circuit.regs a) ?_
  have f := firstExpr (M := M) Fin.elim0 a
  rw [val_sub,X.frozen ha] at f
  have eqn := constantExpr ρ (fun i => val Fin.elim0 (Trace.first machine i)) ha
  rw [eqn,f]
  exact ground hc

theorem stableLibrary (ground : GroundRows M) (logical : LogicalRows M)
    {u : Bool} {p : Plan} {a : X} (ht : Typed u p a) :
    ∀ C ∈ library p a, StableOn (Evidence (M := M)) C := by
  induction ht with
  | old => simp [library]
  | mp _ _ i j =>
    intro C hc
    rw [library,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|h|h
    · exact stableMP
    · exact i _ h
    · exact j _ h
  | gen x _ i =>
    intro C hc
    rw [library,List.mem_cons] at hc
    rcases hc with rfl|h
    · exact stableGen x
    · exact i _ h
  | const hc ha =>
    simpa only [library,List.forall_mem_singleton] using stableConst ground hc ha
  | selfInst v a =>
    simpa only [library,List.forall_mem_singleton] using
      stableLeaf logical (.selfInst v a) trivial
  | k a b =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.k a b) trivial
  | s a b c =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.s a b c) trivial
  | c a b =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.c a b) trivial
  | dist x a b h =>
    simpa only [library,List.forall_mem_singleton] using stableLeaf logical (.dist x a b h) trivial

theorem stable (input : UpperInput) (ground : GroundRows M)
    (scheme : SchemeRows M) (logical : LogicalRows M)
    (C : Clause) (hc : C ∈ Replay.catalogue input) :
    StableOn (Evidence (M := M)) C := by
  simp only [Replay.catalogue,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h|h|h
  · exact stableZero input ground scheme
  · exact stableSeed
  · exact stableStep
  · exact stableStart ground 0 (by decide)
  · exact stableStart ground 1 (by decide)
  · exact stableExtra scheme
  · exact stableMP
  · exact stableLibrary ground logical (stepBlock 0 (by decide)).typed _ h
  · exact stableLibrary ground logical (stepBlock 1 (by decide)).typed _ h
  · exact stableLibrary ground logical (endBlock input).typed _ h

/-- The output proof and conclusion come from the same internally
generated trace. No standard-number interpretation of k is used. -/
theorem generated (input : UpperInput) (ground : GroundRows M)
    (scheme : SchemeRows M) (logical : LogicalRows M) (k : M) :
    ∃ d q,
      sat (ext q (ext d (ext k Fin.elim0)))
        (outputGraph input (.var 2) (.var 1) (.var 0)) ∧ Built q := by
  have h := sound (Replay.certified input) (Fin.elim0 : Fin 0 → M) k
  change sat (ext k Fin.elim0)
    (.ex (.ex (.and (outputGraph input (.var 2) (.var 1) (.var 0))
      (accepts (Replay.catalogue input) (.var 1) (.var 0))))) at h
  simp only [sat_ex,sat_and] at h
  obtain ⟨d,q,graph,accepted⟩ := h
  exact ⟨d,q,graph,fromFixed definableEvidence evidenceZero
    (stable input ground scheme logical) readEvidence
    (ext q (ext d (ext k Fin.elim0))) (.var 1) (.var 0) accepted⟩

#check generated
#print axioms generated
end LTF.EXPORT.Catalogue
