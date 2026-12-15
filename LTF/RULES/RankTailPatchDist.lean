import LTF.RULES.RankTailPatch
import LTF.RULES.DistRank

/-! A newly broken distribution clause has the raised key as its
major universal. Its old Boolean countercondition is strictly below
that key's source degree. This classifies a repair obligation; a false
minor universal is not turned into a negative marker. -/
namespace LTF.RULES.RankTail.Patch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop} {root rootEnv r chosen i a b e : M}

theorem distributionFailure (predicate : Definable P)
    (formed : WF root) (degree : Degree root r)
    (origin : Key.Graph (num 0) rootEnv root chosen)
    (wa : WF a) (wb : WF b)
    (old : Read P (atom 3 (atom 4 i (atom 3 a b))
      (atom 3 a (atom 4 i b))) e)
    (failed : ¬ Read (Terminal P r chosen)
      (atom 3 (atom 4 i (atom 3 a b)) (atom 3 a (atom 4 i b))) e) :
    Key.Graph (num 0) e (atom 4 i (atom 3 a b)) chosen ∧
      RankBoolean.Hull r (atom 3 a (atom 4 i b)) ∧
      Read P a e ∧ ¬ Read P (atom 4 i b) e := by
  let major := atom 4 i (atom 3 a b)
  let minor := atom 3 a (atom 4 i b)
  have before : Read P major e → Read P minor e :=
    (implication predicate major minor e).mp old
  have bad : ¬ (Read (Terminal P r chosen) major e →
      Read (Terminal P r chosen) minor e) :=
    fun clause => failed ((implication (terminalDefined predicate r chosen)
      major minor e).mpr clause)
  have yes : Read (Terminal P r chosen) major e := by
    apply Classical.byContradiction
    intro no
    exact bad (fun yes => (no yes).elim)
  have no : ¬ Read (Terminal P r chosen) minor e :=
    fun yes => bad (fun _ => yes)
  obtain ⟨key,graph⟩ := Key.total e major (num 0)
  obtain ⟨s,rank⟩ := KeyDegree.total major
  have same : key = chosen := by
    rcases (head predicate (RawTree.wfImpIntro wa wb) graph rank).mp yes with
      ⟨previous,small⟩ | same
    · have member : RankBoolean.Hull r minor :=
        DistRank.consequentBelow wa wb rank small
      exact (no ((lowerRead predicate formed degree origin member).mpr
        (before previous))).elim
    · exact same
  have chosenGraph : Key.Graph (num 0) e major chosen := same ▸ graph
  have ranks := Key.measureCoincide formed origin chosenGraph degree rank
  have member : RankBoolean.Hull r minor := by
    have lower := DistRank.consequent wa wb rank
    rwa [← ranks] at lower
  have notBefore : ¬ Read P minor e := fun previous =>
    no ((lowerRead predicate formed degree origin member).mpr previous)
  have counter : ¬ (Read P a e → Read P (atom 4 i b) e) :=
    fun clause => notBefore ((implication predicate a (atom 4 i b) e).mpr clause)
  have antecedent : Read P a e := by
    apply Classical.byContradiction
    intro no
    exact counter (fun yes => (no yes).elim)
  exact ⟨chosenGraph,member,antecedent,fun yes => counter (fun _ => yes)⟩

#print axioms distributionFailure
end LTF.RULES.RankTail.Patch
