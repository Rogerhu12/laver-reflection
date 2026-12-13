import LTF.LA2.Reflexivity
import LTF.B.Classify
import LTF.H.Length

/-! Insert the equality test at a real suffix. A terminal singleton
has no smaller nonempty suffix in this same tape, even at a nonstandard
offset. Thus the induction premise at the test is automatic. -/
namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.B.HeadCheck (Head row one numCons nonzero checkedHead)
open LTF.Endpoint
open LTF.I.Lines (suffix valid active)

set_option maxRecDepth 4096

def line := B.single (.refl 0) (.eq 0 0)
def tape := B.tapeCode line
def out := (B.Fm.eq 0 0).code

theorem accepted {n : Nat} : Proof ([] : Context n) (B.prfAt (.num tape) (.num out)) := by
  apply B.prf_num
  exact B.Prf_iff.mpr ⟨line,.eq 0 0,rfl,rfl,B.single_correct (o := .refl 0) rfl⟩

variable {M : Type} [Ops M] [IsPA M]

private theorem wire : (num tape : M) =
    row (num out) (one 0 (one 5 (num 0))) (num 0) := by
  simp only [tape,line,B.single,B.tapeCode,B.encList,B.Line.code,B.Rule.code,
    B.Origin.code,B.node,id_eq,numCons]
  rfl

private theorem suffixAt (σ : Fin 6 → M) (t : M) :
    sat (ext t σ) suffix ↔ ∃ j, Drops (σ 3) j t := by
  simp only [suffix,sat_ex,sat_suffix]
  rfl

private theorem scanAt (σ : Fin 6 → M) :
    sat (ext (num out) (ext (num tape) σ)) (B.prfAt (.var 1) (.var 0)) := by
  let η := ext (num out) (ext (num tape) σ)
  exact (I.Lines.prf η (.var 1) (.var 0)).mpr
    ((I.Lines.prf η (.num tape) (.num out)).mp (sound accepted η))

private theorem headPos {x : M} (h : Head x) : x ≠ num 0 := by
  cases h <;> exact nonzero _ _

private theorem later {d i y : M} (h : Drops d i y) (k : M) :
    ∀ u, Drops d (add i k) u → le u y := by
  have dd := drops_def d
  apply induction_on (P := fun l => ∀ u, Drops d (add i l) u → le u y)
    k (by unfold le; definable)
  · rw [add_zero]
    exact fun _ e => .inr (drops_unique e h)
  · intro l ih u e
    rw [add_succ] at e
    obtain ⟨x,_,_,_,_,hx⟩ := drops_pair.mp e
    exact le_trans (le_of_lt (snd_lt_pair x u)) (ih _ hx)

private theorem terminal {d i x : M} (h : Drops d i (pair x (num 0))) :
    Drops d (S i) (num 0) := by
  have hle := lt_succ.mp h.2.1
  have hi := lt_of_lt_of_le (lt_add_of_pos_right i (pair_pos x (num 0))) (drops_budget h)
  exact drops_step hi (lt_of_lt_of_le (fst_lt_pair _ _) hle)
    (lt_of_lt_of_le (pair_pos _ _) hle) hle h

private theorem before (σ : Fin 6 → M) (x : M)
    (tail : sat (ext (pair x (num 0)) σ) suffix) (truth : Form 7) :
    sat (ext (pair x (num 0)) σ) (F.Internal.Code.below (valid truth)) := by
  obtain ⟨i,hi⟩ := (suffixAt ..).mp tail
  apply (I.Lines.below_iff ..).mpr
  intro y hy sy c check
  obtain ⟨j,hj⟩ := (suffixAt ..).mp sy
  have hn : y ≠ num 0 :=
    headPos (checkedHead (ext c (ext y σ)) (.var 1) (.var 0) check)
  have leji : le j i := by
    obtain ⟨u,v,hv⟩ := (H.zero_or_pair y).resolve_left hn
    rw [hv] at hj
    exact lt_succ.mp (H.index_lt (terminal hi) hj)
  have bound : le (pair x (num 0)) y := by
    rcases leji with h|rfl
    · obtain ⟨k,hk⟩ := lt_iff_add.mp h
      rw [hk] at hi
      exact later hj (S k) _ hi
    · exact .inr (drops_unique hi hj)
  exact False.elim (not_lt_of_le bound hy)

theorem firstFailure (σ : Fin 6 → M) (tail : sat (ext (num tape) σ) suffix) :
    sat (ext (num tape) σ) (F.Internal.Code.below (valid r.truth)) ∧
    sat (ext (num tape) σ) (I.Lines.table r.truth).logic ∧
    ¬ sat (ext (num tape) σ) (valid r.truth) := by
  have pr := scanAt σ
  refine ⟨?_,(sat_and ..).mpr ⟨(sat_and ..).mpr ⟨tail,(sat_ex ..).mpr ⟨num out,pr⟩⟩,
    ?_⟩,?_⟩
  · rw [wire] at tail ⊢
    exact before σ _ tail _
  · simp only [I.Instruction.logical,I.Instruction.starts,sat_ex,sat_and,sat]
    exact ⟨num 5,pair (num 0) (num 0),B.HeadCheck.small (i := 5) (by decide),
      num out,num 0,wire⟩
  · intro v
    have hy := (I.sat_skip σ (num tape) (num out) r.truth).mp (v tail (num out) pr)
    exact refute (ext (num out) σ) codeEq hy

/-- This is a condition on the original d, with a fully internal
suffix index. No projection to an external list is used. -/
def endsInRefl : Form 6 := suffix.inst (.num tape)

/-- The failure is expressed in the actual line language, including
the complete prior. It makes no assertion about the independent
triple acceptance, failed trial or chosen numeric list. -/
def failure : Form 7 :=
  .and (I.Lines.table r.truth).prior
    (.and (I.Lines.table r.truth).logic (.neg (valid r.truth)))

theorem terminalFailure :
    Proof [] (.imp endsInRefl (failure.inst (.num tape))) := by
  apply I.consequence
  intro N o a σ _
  rw [sat,endsInRefl,sat_inst,sat_inst]
  intro last
  obtain ⟨prev,head,bad⟩ := firstFailure σ last
  exact (sat_and ..).mpr ⟨prev,(sat_and ..).mpr ⟨head,bad⟩⟩

theorem sameTape :
    Proof [] (.imp (.eq (.var 3) (.num tape) : Form 6) (.ex failure)) := by
  apply I.consequence
  intro N o a σ _
  rw [sat,sat,sat_ex]
  intro h
  have last : sat σ endsInRefl := by
    rw [endsInRefl,sat_inst,suffixAt]
    exact ⟨num 0,drops_zero.mpr h.symm⟩
  exact ⟨num tape,(sat_inst ..).mp (sound terminalFailure σ last)⟩

/-- The stripped sequent with just the prior is refuted in PA. -/
theorem existsFailure :
    Proof [] (.ex (.ex (.ex (.ex (.ex (.ex (.ex failure))))))) := by
  apply I.consequence
  intro N o a σ _
  let z : N := num 0
  simp only [sat_ex]
  let η := ext z (ext z (ext z (ext (num tape) (ext z (ext z σ)))))
  obtain ⟨t,ht⟩ := (sat_ex ..).mp (sound sameTape η rfl)
  exact ⟨z,z,num tape,z,z,z,t,ht⟩

#print axioms terminalFailure
#print axioms existsFailure

theorem necessary (h : r.Logical) : Proof r.plan.localCtx (.neg endsInRefl) := by
  apply I.consequence
  intro N o a σ g
  rw [sat,endsInRefl,sat_inst]
  intro last
  obtain ⟨prior,head,bad⟩ := firstFailure σ last
  have ctx : SatCtx (ext (num tape) σ) r.context := ((raise_iff _).mpr g).cons prior
  exact bad (soundCtx h _ ctx head)

/-- The input name is the newly quantified slot. The check remains
B.prfAt on the very suffix named by the ambient slot, in any lane. -/
def hasReflexive : Form 7 :=
  .ex (B.prfAt (.var 1) (B.Internal.nodeT 0 [.var 0,.var 0]))

theorem incompatible : Proof [] (.imp (valid r.truth) (.imp suffix (.neg hasReflexive))) := by
  apply I.consequence
  intro N o a ρ _
  let σ := fun j : Fin 6 => ρ j.succ
  have he : ρ = ext (ρ 0) σ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [he,sat,sat,sat,hasReflexive,sat_ex]
  rintro v last ⟨i,pr⟩
  let η := ext (ρ 0) σ
  let check : sat (ext (diag i) η) (B.prfAt (.var 1) (.var 0)) :=
    (I.Lines.prf _ _ _).mpr ((I.Lines.prf (ext i η) (.var 1)
      (B.Internal.nodeT 0 [.var 0,.var 0])).mp pr)
  have yes := (I.sat_skip σ (ρ 0) (diag i) r.truth).mp (v last _ check)
  exact refute (ext (diag i) σ) (i := i) rfl yes

theorem excludesDiagonal (h : r.Logical) :
    Proof r.context (.imp (I.Lines.table r.truth).logic (.neg hasReflexive)) := by
  apply Proof.intro
  have head := Proof.here (I.Lines.table r.truth).logic r.context
  have vv := (h.more _).mp head
  exact ((incompatible.weak (by intro p hp; cases hp)).mp vv).mp head.fst.fst

#print axioms incompatible
#print axioms accepted
#print axioms firstFailure
#print axioms necessary
end LTF.LA2
