import LTF.RULES.RankTailResponseMinimum
import LTF.RULES.RankTailActualTruth
import LTF.RULES.RankTailWindowClosure

/-! A least responding false universal has no failed original raw
tail anywhere in the fixed old query prefix. Distribution uses the
actual same-family response of its strictly smaller target. This
does not assert that changing the head yields a new family member. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h ceiling seedP seedS bottom old head tail env : M}

private theorem aliasRank
    (selected : Minimum F h bottom bottom old)
    (graph : Key.Graph (num 0) env head selected.key) :
    Degree head selected.degree := by
  obtain ⟨q,rank⟩ := KeyDegree.total head
  have same := Key.measureCoincide
    (RawTree.wfAllIntro selected.binder selected.formed)
    selected.graph graph selected.rank rank
  exact same.symm ▸ rank

theorem Minimum.rawTail
    (selected : Minimum F h bottom bottom old)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (row : FiniteCut.AtWindow bottom head tail env)
    (typed : Assignment.Admissible (names h) env)
    (graph : Key.Graph (num 0) env head selected.key) :
    mark old tail env := by
  have tailPoint := WindowClosure.tailPoint row
  have tailHistory := lt_of_lt_of_le tailPoint selected.above
  have transfer := selected.matching (pair tail env) tailPoint
  rcases row.1 with ⟨i,name,a,equal,wf,safe,sub⟩ |
    ⟨i,a,b,equal,target,wa,wb,fresh⟩ | ⟨i,a,equal,target,wf⟩
  · subst head
    have same := Patch.sameBinder selected.graph graph
    subst i
    exact transfer.mpr
      (Responds.instanceAt actual selected.response selected.stable
        selected.formed selected.typed selected.graph wf safe sub typed graph tailHistory)
  · subst head tail
    have same := Patch.sameBinder selected.graph graph
    subst i
    have response := Responds.alias actual selected.response
      selected.formed (RawTree.wfImpIntro wa wb) selected.typed typed
      selected.graph graph
    have guardPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.leftSmall 3 a (atom 4 selected.binder b))) tailPoint
    have targetPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 a (atom 4 selected.binder b))) tailPoint
    have implication := prefixImplication actual selected.stable typed tailHistory
    apply transfer.mpr
    apply implication.mpr
    intro condition
    have targetResponse := Responds.drop actual response wa fresh typed
      (lt_of_lt_of_le guardPoint selected.above) condition
    obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 selected.binder b)
    have lower := DistRank.targetBelow (aliasRank selected graph) rank
    have yes := selected.lowerTrue
      (le_refl selected.historyCut)
      (ExtendibleTables.Prefix.refl selected.historyCut selected.history)
      selected.stable targetPoint wb typed rank lower targetResponse
    exact (selected.matching (pair (atom 4 selected.binder b) env) targetPoint).mp yes
  · subst head tail
    have same := Patch.sameBinder selected.graph graph
    subst i
    exact transfer.mpr
      (Responds.selfAt actual selected.response selected.stable
        selected.formed selected.typed selected.graph wf typed graph tailHistory)

/-- The conclusion covers the entire given finite catalogue of
same-key original requests. No enlargement of the old prefix is made. -/
theorem Minimum.allRawTails
    (selected : Minimum F h bottom bottom old)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table) :
    ∀ head tail env, FiniteCut.AtWindow bottom head tail env →
      Assignment.Admissible (names h) env →
      Key.Graph (num 0) env head selected.key → mark old tail env :=
  fun _ _ _ row typed graph => selected.rawTail actual row typed graph

#print axioms Minimum.rawTail
#print axioms Minimum.allRawTails
end LTF.RULES.RankTail.RelativeResponses
