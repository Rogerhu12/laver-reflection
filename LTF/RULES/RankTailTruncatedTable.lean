import LTF.RULES.RankTailTruncate
import LTF.RULES.CheckedTables

/-! Strict key truncation gives every higher-major logical row
automatically. Only lower-major rows are required of the old reading.
The raw code cutoff and structural degree cutoff are independent. -/
namespace LTF.RULES.RankTail.Truncate
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (negCode)
open LTF.LA2.Checker (WF Safe Subst Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {r e cut p s c d x y a b i : M}

def LowInstances (P : M → Prop) (e r cut : M) :=
  ∀ x y a d q, lt (KeyTruth.instCode x a d) cut →
    WF a → Safe x y a → Subst x y a d →
    Degree (atom 4 x a) q → lt q r → Read P (KeyTruth.instCode x a d) e

def LowDistribution (P : M → Prop) (e r cut : M) :=
  ∀ i a b q, WF a → WF b → Absent i a →
    lt (DistGeneral.code i a b) cut →
    Degree (atom 4 i (atom 3 a b)) q → lt q r →
      Read P (DistGeneral.code i a b) e

def LowSelf (P : M → Prop) (e r cut : M) :=
  ∀ i a q, WF a → lt (atom 4 i a) cut →
    Degree (atom 4 i a) q → lt q r →
      Read P (atom 4 i a) e → Read P a e

theorem instantiation (predicate : Definable P) (old : LowInstances P e r cut)
    (small : lt (KeyTruth.instCode x a d) cut)
    (wf : WF a) (safe : Safe x y a) (sub : Subst x y a d) :
    Read (Terminal P r) (KeyTruth.instCode x a d) e := by
  apply (implication (terminalDefined predicate r) (atom 4 x a) d e).mpr
  intro yes
  obtain ⟨key,graph⟩ := Key.total e (atom 4 x a) (num 0)
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 x a)
  obtain ⟨before,lower⟩ := (head predicate wf graph rank).mp yes
  have clause := old x y a d q small wf safe sub rank lower
  have target := (implication predicate (atom 4 x a) d e).mp clause before
  obtain ⟨t,degree⟩ := KeyDegree.total d
  have member : RankSlice.Family r d :=
    ⟨RawTree.substWF wf sub,t,degree,
      lt_trans (KeyDegree.substitutedBelow wf safe sub rank degree) lower⟩
  exact (lowerRead predicate (RankBoolean.base member)).mpr target

theorem distribution (predicate : Definable P) (old : LowDistribution P e r cut)
    (wa : WF a) (wb : WF b) (absent : Absent i a)
    (small : lt (DistGeneral.code i a b) cut) :
    Read (Terminal P r) (DistGeneral.code i a b) e := by
  apply (implication (terminalDefined predicate r)
    (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mpr
  intro yes
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i (atom 3 a b)) (num 0)
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 i (atom 3 a b))
  obtain ⟨before,lower⟩ := (head predicate (RawTree.wfImpIntro wa wb) graph rank).mp yes
  have clause := old i a b q wa wb absent small rank lower
  have target := (implication predicate
    (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b)) e).mp clause before
  exact (lowerRead predicate
    (DistRank.consequentBelow wa wb rank (.inl lower))).mpr target

theorem selfInstance (predicate : Definable P) (old : LowSelf P e r cut)
    (wf : WF a) (small : lt (atom 4 i a) cut)
    (yes : Read (Terminal P r) (atom 4 i a) e) : Read (Terminal P r) a e := by
  obtain ⟨key,graph⟩ := Key.total e (atom 4 i a) (num 0)
  obtain ⟨q,rank⟩ := KeyDegree.total (atom 4 i a)
  obtain ⟨before,lower⟩ := (head predicate wf graph rank).mp yes
  obtain ⟨t,degree⟩ := KeyDegree.total a
  have member : RankSlice.Family r a :=
    ⟨wf,t,degree,lt_trans (KeyDegree.forallBody wf rank degree) lower⟩
  exact (lowerRead predicate (RankBoolean.base member)).mpr
    (old i a q wf small rank lower before)

/-- The old reading is required to know only rows whose universal
major is strictly below r. The result is a full actual checked table
at cut, including higher-major rows, equality and reflexivity. -/
theorem complete (predicate : Definable P) (atomic : AtomicAt P e)
    (instances : LowInstances P e r cut) (distributions : LowDistribution P e r cut)
    (own : LowSelf P e r cut) (closed : RankPersistent.Closed r p s)
    (signs : ∀ c, lt c cut →
      (mark p c e → Read P c e) ∧ (mark s c e → ¬ Read P c e)) :
    ∃ t, CheckedTables.Family p s e cut t ∧
      (∀ c, lt c cut → (bit t c ↔ Read (Terminal P r) c e)) ∧
      (∀ c, lt c cut → RankBoolean.Hull r c → (bit t c ↔ Read P c e)) := by
  have dp : Definable (fun c : M => Read (Terminal P r) c e) := by
    unfold Definable
    exact app₂ (defined (terminalDefined predicate r)) (dt_var 0) (dt_const e)
  obtain ⟨t,put,get⟩ := B.HeadCheck.table dp cut
  have reads (c : M) (small : lt c cut) : bit t c ↔ Read (Terminal P r) c e :=
    ⟨get c,put c small⟩
  have laws : Free.Laws cut t := by
    intro c small a
    constructor
    · intro equal
      subst c
      have child := lt_trans (Choice.negSmall a) small
      exact (reads _ small).trans
        ((negation (terminalDefined predicate r) a e).trans (not_congr (reads a child).symm))
    · intro b equal
      subst c
      have left := lt_trans (Choice.leftSmall 3 a b) small
      have right := lt_trans (Choice.rightSmall 3 a b) small
      exact (reads _ small).trans
        ((implication (terminalDefined predicate r) a b e).trans
          (imp_congr (reads a left).symm (reads b right).symm))
  have assertions : ∀ c, lt c cut → Free.Asserts p s c e (bit t c) := by
    intro c small
    constructor
    · intro hit
      exact (reads c small).mpr
        ((lowerRead predicate (RankBoolean.base (closed c e (.inl hit)))).mpr
          ((signs c small).1 hit))
    · intro hit yes
      exact (signs c small).2 hit
        ((lowerRead predicate (RankBoolean.base (closed c e (.inr hit)))).mp
          ((reads c small).mp yes))
  have family : CheckedTables.Family p s e cut t := by
    refine ⟨⟨laws,assertions⟩,?_,?_,?_,?_,?_⟩
    · intro x y a d small wf safe run
      exact (reads _ small).mpr (instantiation predicate instances small wf safe run)
    · intro i a b wa wb absent small
      exact (reads _ small).mpr (distribution predicate distributions wa wb absent small)
    · intro x y a d small wf safe run
      exact (reads _ small).mpr
        (substitution (terminalDefined predicate r) (equality predicate atomic) wf safe run)
    · intro i a wf small yes
      have child := lt_trans (Choice.rightSmall 4 i a) small
      exact (reads a child).mpr
        (selfInstance predicate own wf small ((reads _ small).mp yes))
    · intro x small
      obtain ⟨z,lookup⟩ := Diagonal.existsLookup e x
      exact (reads _ small).mpr
        ((equality (r := r) predicate atomic x x z z lookup lookup).mpr rfl)
  exact ⟨t,family,reads,fun c small member =>
    (reads c small).trans (lowerRead predicate member)⟩

#print axioms instantiation
#print axioms distribution
#print axioms selfInstance
#print axioms complete
end LTF.RULES.RankTail.Truncate
