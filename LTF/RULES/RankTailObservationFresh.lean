import LTF.RULES.RankTailObservationTarget
import LTF.RULES.KeyRelease
import LTF.RULES.KeyAgreement

/-! A fresh distribution antecedent has a genuinely small visible
representative. Release the protected binder at the representative's
own current value; freshness removes the corresponding update on the
alias side. Thus protecting the original visible priorities already
protects the whole antecedent, not only the right universal target. -/
namespace LTF.RULES.RankTail.Conditional
open LTF.A.Model LTF.H6
open Diagonal (atom)
open LTF.LA2.Checker (WF Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {i c a b e f key : M}

/-- The canonical left child and the fresh alias antecedent have
the same unprotected value key, at the original assignments. -/
theorem leftFresh (formed : WF c) (wa : WF a) (fresh : Absent i a)
    (first : Key.Graph (num 0) e (atom 4 i c) key)
    (second : Key.Graph (num 0) f (atom 4 i (atom 3 a b)) key) :
    ∃ left right leftKey, c = atom 3 left right ∧ WF left ∧
      Key.Graph (num 0) e left leftKey ∧
      Key.Graph (num 0) f a leftKey := by
  obtain ⟨aliasScope,bodyKey,header,aliasAdds,aliasBody⟩ := second.all
  obtain ⟨leftKey,rightKey,bodyEqual,aliasLeft,aliasRight⟩ := aliasBody.imp
  have root : Key.Graph (num 0) e (atom 4 i c)
      (atom 4 (Key.boundKey i) (atom 3 leftKey rightKey)) := by
    rw [header,bodyEqual] at first
    exact first
  obtain ⟨other,scope,same,adds,bodyGraph⟩ := root.outputAll
  have bodies : c = other := (pair_inj (pair_inj (pair_inj same).2).2).1
  subst other
  obtain ⟨left,right,shape,rootLeft,rootRight⟩ := bodyGraph.outputImp
  have sourceWF : WF left := (DistFresh.wfImpChildren (shape ▸ formed)).1
  have aliasMoved := aliasLeft.changeScope
    (fun n => (aliasAdds n).trans (adds n).symm)
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup e i
  have unchanged : Assignment.Change e i value e :=
    ⟨lookup,fun _ _ _ hit => hit⟩
  obtain ⟨updated,next⟩ := Choice.nextExists f i value
  obtain ⟨sourceKey,sourceGraph⟩ := Key.total e left (num 0)
  obtain ⟨targetKey,targetGraph⟩ := Key.total f a (num 0)
  obtain ⟨updatedKey,updatedGraph⟩ := Key.total updated a (num 0)
  have released : sourceKey = updatedKey :=
    Key.release sourceWF adds unchanged next.1
      rootLeft aliasMoved sourceGraph updatedGraph
  have invariant : targetKey = updatedKey :=
    Key.absentChange wa fresh next.1 targetGraph updatedGraph
  have keys : sourceKey = targetKey := released.trans invariant.symm
  exact ⟨left,right,sourceKey,shape,sourceWF,sourceGraph,keys.symm ▸ targetGraph⟩

#print axioms leftFresh
end LTF.RULES.RankTail.Conditional

namespace LTF.RULES.RankTail.ObservationPatch
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {P : M → Prop}
variable {h nodes priority degree chosen i a b e majorKey majorDegree : M}

/-- The representative uses the original visible major assignment;
no new assignment or enlarged point window is needed. -/
theorem antecedentVisible (wa : WF a) (fresh : Absent i a)
    (major : Key.Graph (num 0) e (atom 4 i (atom 3 a b)) majorKey)
    (visible : Visible h nodes majorKey) :
    ∃ left env key, WF left ∧ Assignment.Admissible (names h) env ∧
      lt (pair left env) nodes ∧
      Key.Graph (num 0) env left key ∧ Key.Graph (num 0) e a key := by
  obtain ⟨body,env,formed,typed,point,origin⟩ :=
    VisibleAlias.universal major visible
  obtain ⟨left,right,key,shape,wf,leftGraph,aliasGraph⟩ :=
    Conditional.leftFresh formed wa fresh origin major
  have below : lt left body := by
    rw [shape]
    exact Choice.leftSmall 3 left right
  have smaller := MultiArchiveMax.pointSmall
    (.inl (lt_trans below (Choice.rightSmall 4 i body))) point
  exact ⟨left,env,key,wf,typed,smaller,leftGraph,aliasGraph⟩

/-- Freshness gives the missing preservation of the Boolean guard,
even when the displayed row assignment is outside the old window. -/
theorem antecedentKept
    (predicate : Definable P) (invisible : ¬ Visible h nodes chosen)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (major : Key.Graph (num 0) e (atom 4 i (atom 3 a b)) majorKey)
    (atRank : Degree (atom 4 i (atom 3 a b)) majorDegree)
    (within : le majorDegree priority) (visible : Visible h nodes majorKey) :
    Truncate.Read (Terminal P h nodes priority degree chosen) a e ↔
      Truncate.Read P a e := by
  obtain ⟨left,env,key,formed,typed,small,leftGraph,aliasGraph⟩ :=
    antecedentVisible wa fresh major visible
  obtain ⟨sourceDegree,sourceRank⟩ := KeyDegree.total a
  obtain ⟨leftDegree,leftRank⟩ := KeyDegree.total left
  have same : sourceDegree = leftDegree :=
    Key.measureCoincide wa aliasGraph leftGraph sourceRank leftRank
  have below : lt leftDegree majorDegree := by
    have lower := DistRank.antecedentBelow wa wb atRank sourceRank
    exact same ▸ lower
  have member : RankBoolean.Hull (S priority) left :=
    RankBoolean.base ⟨formed,leftDegree,leftRank,
      lt_trans (lt_of_lt_of_le below within) (lt_succ_self priority)⟩
  have kept := priorityRead (degree := degree) predicate invisible member typed small
  have newer :
      Truncate.Read (Terminal P h nodes priority degree chosen) a e ↔
        Truncate.Read (Terminal P h nodes priority degree chosen) left env :=
    (Truncate.readAt aliasGraph).trans (Truncate.readAt leftGraph).symm
  have older : Truncate.Read P left env ↔ Truncate.Read P a e :=
    (Truncate.readAt leftGraph).trans (Truncate.readAt aliasGraph).symm
  exact newer.trans (kept.trans older)

/-- Every distribution tail of a protected visible major is kept.
In particular the alleged old-false/new-true fresh-guard failure
cannot occur for this actual observation-preserving patch. -/
theorem distributionRead
    (predicate : Definable P) (invisible : ¬ Visible h nodes chosen)
    (wa : WF a) (wb : WF b) (fresh : Absent i a)
    (major : Key.Graph (num 0) e (atom 4 i (atom 3 a b)) majorKey)
    (atRank : Degree (atom 4 i (atom 3 a b)) majorDegree)
    (within : le majorDegree priority) (visible : Visible h nodes majorKey) :
    Truncate.Read (Terminal P h nodes priority degree chosen)
        (atom 3 a (atom 4 i b)) e ↔
      Truncate.Read P (atom 3 a (atom 4 i b)) e := by
  have antecedent := antecedentKept (degree := degree) predicate invisible
    wa wb fresh major atRank within visible
  obtain ⟨key,origin,targetVisible⟩ := targetVisible major visible
  obtain ⟨rank,targetRank⟩ := KeyDegree.total (atom 4 i b)
  have targetBound : le rank priority :=
    le_trans (.inl (DistRank.targetBelow atRank targetRank)) within
  have target := headKept (degree := degree) predicate invisible wb
    origin targetRank targetBound targetVisible
  exact (Truncate.implication
    (terminalDefined predicate h nodes priority degree chosen) a (atom 4 i b) e).trans
    ((imp_congr antecedent target).trans
      (Truncate.implication predicate a (atom 4 i b) e).symm)

#print axioms antecedentVisible
#print axioms antecedentKept
#print axioms distributionRead
end LTF.RULES.RankTail.ObservationPatch
