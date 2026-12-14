import LTF.RULES.RankTailFiniteCut

/-! The negative branch of an actual finite universal cut.
Deleting exactly one whole value-key class preserves every strictly
lower Boolean query. Together with FiniteCut.cofactorTrue this gives
both exact branches; no satisfiability of their lower goals is assumed. -/
namespace LTF.RULES.RankTail.Delete
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read readAt)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {r c f key chosen root rootEnv i a e : M}

def Terminal (P : M → Prop) (chosen key : M) := P key ∧ key ≠ chosen

theorem terminalDefined (predicate : Definable P) (chosen : M) :
    Definable (Terminal P chosen) := by
  unfold Definable Terminal
  exact dp_and (app₁ predicate (dt_var 0))
    (dp_not (dp_eq (dt_var 0) (dt_const chosen)))

theorem head (predicate : Definable P)
    (graph : Key.Graph (num 0) e (atom 4 i a) key) :
    Read (Terminal P chosen) (atom 4 i a) e ↔
      Read P (atom 4 i a) e ∧ key ≠ chosen := by
  have leaf : Free.Leaf key := Key.leaf graph ⟨i,a,.inr (.inr rfl)⟩
  have old : Read P (atom 4 i a) e ↔ P key :=
    (readAt graph).trans (BooleanValue.truthLeaf predicate leaf)
  exact ((readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined predicate chosen) leaf)).trans
      (and_congr old.symm Iff.rfl)

theorem lowerTruth (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) (graph : Key.Graph (num 0) f c key) :
    BooleanValue.Truth (Terminal P chosen) key ↔ BooleanValue.Truth P key := by
  let R := fun c => ∀ key, RankBoolean.Hull r c → Key.Graph (num 0) f c key →
    (BooleanValue.Truth (Terminal P chosen) key ↔ BooleanValue.Truth P key)
  have dp : Definable R := by
    unfold Definable R
    apply dp_all
    apply dp_imp
    · exact app₁ (RankBoolean.defined r) (dt_var 1)
    apply dp_imp
    · exact app₄ Key.defGraph (dt_const (num 0)) (dt_const f) (dt_var 1) (dt_var 0)
    exact dp_iff
      (app₁ (BooleanValue.truthDef (terminalDefined predicate chosen)) (dt_var 0))
      (app₁ (BooleanValue.truthDef predicate) (dt_var 0))
  suffices R c from this key member graph
  apply strong_induction_on c dp
  intro c ih key member graph
  have atLeaf (leaf : Free.Leaf c) :
      BooleanValue.Truth (Terminal P chosen) key ↔ BooleanValue.Truth P key := by
    obtain ⟨wf,s,rank,small⟩ := RankBoolean.leafFamily member leaf
    have different : key ≠ chosen := by
      intro same
      have ranks := Key.measureCoincide formed origin (same ▸ graph) degree rank
      rw [← ranks] at small
      exact lt_irrefl _ small
    have equal : Terminal P chosen key ↔ P key :=
      ⟨And.left,fun yes => ⟨yes,different⟩⟩
    exact (BooleanValue.truthLeaf (terminalDefined predicate chosen)
      (Key.leaf graph leaf)).trans
      (equal.trans (BooleanValue.truthLeaf predicate (Key.leaf graph leaf)).symm)
  obtain ⟨a,b,kind⟩ := RawTree.wfCases (RankBoolean.formed member)
  rcases kind with rfl | rfl | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_⟩
  · exact atLeaf ⟨a,b,.inl rfl⟩
  · exact atLeaf ⟨a,b,.inr (.inl rfl)⟩
  · obtain ⟨q,rfl,child⟩ := graph.neg
    exact (BooleanValue.truthNegative (terminalDefined predicate chosen) q).trans
      ((not_congr (ih a (Choice.negSmall a) q (RankBoolean.negative member) child)).trans
        (BooleanValue.truthNegative predicate q).symm)
  · obtain ⟨q,t,rfl,left,right⟩ := graph.imp
    have children := RankBoolean.implication member
    exact (BooleanValue.truthImplication (terminalDefined predicate chosen) q t).trans
      ((imp_congr (ih a (Choice.leftSmall 3 a b) q children.1 left)
        (ih b (Choice.rightSmall 3 a b) t children.2 right)).trans
        (BooleanValue.truthImplication predicate q t).symm)
  · exact atLeaf ⟨a,b,.inr (.inr rfl)⟩

theorem lowerRead (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (member : RankBoolean.Hull r c) :
    Read (Terminal P chosen) c f ↔ Read P c f := by
  obtain ⟨key,graph⟩ := Key.total f c (num 0)
  exact (readAt graph).trans
    ((lowerTruth predicate formed degree origin member graph).trans (readAt graph).symm)


#print axioms terminalDefined
#print axioms head
#print axioms lowerRead
end LTF.RULES.RankTail.Delete

namespace LTF.RULES.RankTail.FiniteCut
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open Patch (Read)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {rows kept goals chosen r rootBody rootEnv binder head tail env : M}

private theorem retainedDelete (predicate : Definable P)
    (law : Clause head tail)
    (other : ¬ Key.Graph (num 0) env head chosen) :
    Read (Delete.Terminal P chosen) head env ↔ Read P head env := by
  obtain ⟨i,a,rfl,_⟩ := law.universalHead
  obtain ⟨key,graph⟩ := Key.total env (atom 4 i a) (num 0)
  have different : key ≠ chosen := fun equal => other (equal ▸ graph)
  exact (Delete.head predicate graph).trans
    ⟨And.left,fun yes => ⟨yes,different⟩⟩

/-- All rows with the selected head become vacuous. Other heads and
all actual tails retain their old values. -/
theorem cofactorFalse (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) r)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (valid : Valid rows) (bounded : AtMost r rows)
    (splitting : Split chosen rows kept goals) :
    Satisfied (Delete.Terminal P chosen) rows ↔ Satisfied P kept := by
  have tailSame (head tail env : M) (hit : At rows head tail env) :
      Read (Delete.Terminal P chosen) tail env ↔ Read P tail env := by
    obtain ⟨q,degree,small⟩ := bounded head tail env hit
    exact Delete.lowerRead predicate (RawTree.wfAllIntro binder formed) rank origin
      (RankBoolean.mono ((valid head tail env hit).lower degree) small)
  constructor
  · intro allRows head tail env hit yes
    have old := (splitting.1 head tail env).mp hit
    have atHead := (retainedDelete predicate (valid head tail env old.1) old.2).mpr yes
    exact (tailSame head tail env old.1).mp (allRows head tail env old.1 atHead)
  · intro remaining head tail env hit yes
    by_cases same : Key.Graph (num 0) env head chosen
    · obtain ⟨i,a,shape,_⟩ := (valid head tail env hit).universalHead
      subst head
      have falseKey := ((Delete.head predicate same).mp yes).2
      exact (falseKey rfl).elim
    · have before := (retainedDelete predicate (valid head tail env hit) same).mp yes
      exact (tailSame head tail env hit).mpr
        (remaining head tail env ((splitting.1 head tail env).mpr ⟨hit,same⟩) before)

/-- Both branches share the same internally coded residual clauses.
Only the true branch demands the selected key's lower consequents. -/
theorem eliminate (predicate : Definable P)
    (formed : WF rootBody)
    (rank : Degree (atom 4 binder rootBody) r)
    (origin : Key.Graph (num 0) rootEnv (atom 4 binder rootBody) chosen)
    (valid : Valid rows) (bounded : AtMost r rows) :
    ∃ kept goals, Split chosen rows kept goals ∧ Valid kept ∧ AtMost r kept ∧
      (∀ c e, mark goals c e → RankBoolean.Hull r c) ∧
      (Satisfied (Patch.Terminal P r chosen) rows ↔
        Satisfied P kept ∧ Demands P goals) ∧
      (Satisfied (Delete.Terminal P chosen) rows ↔ Satisfied P kept) := by
  obtain ⟨kept,goals,splitting⟩ := split chosen rows
  exact ⟨kept,goals,splitting,splitting.valid valid,splitting.atMost bounded,
    splitting.goalsLower valid bounded,
    cofactorTrue predicate formed rank origin valid bounded splitting,
    cofactorFalse predicate formed rank origin valid bounded splitting⟩

#print axioms cofactorFalse
#print axioms eliminate
end LTF.RULES.RankTail.FiniteCut
