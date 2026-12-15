import LTF.RULES.RankTailBoundedClauses
import LTF.RULES.RankTailBoundedBudget

/-! Initial finite-value responses come from actual positive parent
rows. A failed raw clause either contradicts those responses or
projects a false responding right child into the parent's own point
window. No previously chosen unbounded minimum is used. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS minimumNodes rows queryNodes points historyCut current
  i body env degree key values : M}

theorem seedResponds
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (budget : Budget minimumNodes rows queryNodes points)
    (marked : mark seedP (atom 4 i body) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree r)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 4 i body) env) minimumNodes) :
    Responds F h (prefixWitnessLimit queryNodes) historyCut current i body env := by
  intro value updated below domain next
  refine ⟨add (prefixWitnessLimit queryNodes) points,?_⟩
  intro cut table large good _
  obtain ⟨⟨p,s,u,v,source,keep,left,right,joint⟩,_⟩ := actual cut table good
  have valueRoom : le (prefixWitnessLimit queryNodes) cut :=
    le_trans (le_add_right (prefixWitnessLimit queryNodes) points) large
  have pointRoom : le points cut :=
    le_trans (le_add_left (prefixWitnessLimit queryNodes) points) large
  have query : lt (pair body updated) cut :=
    lt_of_lt_of_le
      (budget.allUpdates i body env value updated (budget.sourcePoint small) below next)
      pointRoom
  have present : mark p (atom 4 i body) env := keep.1 _ _ marked
  obtain ⟨other,step,forced⟩ :=
    ((source (atom 4 i body) env (.inl present)).2.2.2
      i body degree rfl rank).1 present value
        (.inl (lt_of_lt_of_le below valueRoom)) domain
  have same : other = updated := Choice.nextUnique step next
  subst other
  exact (joint.forces (Assignment.preserves typed domain next.1) query
    (FiniteMarked.TailForces.onHigher forced within left right)).mpr trivial

/-- A real failed clause yields a bounded-response witness inside
the original parent's point window. Instantiation and self cannot be
the failed case once the actual lookup budget is available. -/
theorem fromRuleFailure
    (defined : Definable₂ F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree)
    (small : lt (pair (atom 4 i body) env) minimumNodes)
    (inside : le minimumNodes historyCut)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    (response : Responds F h values historyCut current i body env)
    {head tail aliasEnv : M}
    (law : FiniteCut.Clause head tail)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (node : lt (pair head aliasEnv) queryNodes)
    (budget : le (prefixWitnessLimit queryNodes) values)
    (tailPoint : lt (pair tail aliasEnv) historyCut)
    (aliasGraph : Key.Graph (num 0) aliasEnv head key)
    (failed : ¬ mark current tail aliasEnv) :
    ∃ selected : Minimum F h values minimumNodes historyCut current,
      lt selected.degree degree := by
  rcases law with ⟨j,name,a,headEqual,wa,safe,sub⟩ |
    ⟨j,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨j,a,headEqual,tailEqual,wa⟩
  · subst head
    exact (failed (Responds.instanceAt actual response stable wf typed origin
      wa safe sub admitted aliasGraph node budget tailPoint)).elim
  · subst head tail
    have binders : i = j := Patch.sameBinder origin aliasGraph
    subst j
    have implication := RelativeResponses.prefixImplication actual stable admitted tailPoint
    have condition : mark current a aliasEnv := by
      apply Classical.byContradiction
      intro denied
      exact failed (implication.mpr (fun yes => (denied yes).elim))
    have deniedTarget : ¬ mark current (atom 4 i b) aliasEnv :=
      fun yes => failed (implication.mpr (fun _ => yes))
    obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
      Conditional.rightHead origin aliasGraph
    have children : WF left ∧ WF right :=
      DistFresh.wfImpChildren (shape ▸ wf)
    have sourceGraph : Key.Graph (num 0) env (atom 4 i (atom 3 left right)) key :=
      shape ▸ origin
    have sourceResponse : Responds F h values historyCut current i
        (atom 3 left right) env := shape ▸ response
    have displayed := Responds.alias actual sourceResponse
      (RawTree.wfImpIntro children.1 children.2) (RawTree.wfImpIntro wa wb)
      typed admitted sourceGraph aliasGraph
    have conditionPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.leftSmall 3 a (atom 4 i b))) tailPoint
    have targetPoint := MultiArchiveMax.pointSmall
      (le_of_lt (Choice.rightSmall 3 a (atom 4 i b))) tailPoint
    have dropped := Responds.drop actual displayed wa absent admitted conditionPoint condition
    have projected := Responds.alias actual dropped wb children.2
      admitted typed aliasTarget rootTarget
    have rightBelow : lt right body := by
      rw [shape]
      exact Choice.rightSmall 3 left right
    have projectedPoint : lt (pair (atom 4 i right) env) minimumNodes :=
      MultiArchiveMax.pointSmall
        (le_of_lt (Conditional.headSmall i rightBelow)) small
    have projectedFalse : ¬ mark current (atom 4 i right) env := by
      intro yes
      exact deniedTarget ((RelativeResponses.prefixCoherent actual stable
        (RawTree.wfAllIntro i children.2) (RawTree.wfAllIntro i wb)
        typed admitted (lt_of_lt_of_le projectedPoint inside) targetPoint
        rootTarget aliasTarget).mp yes)
    obtain ⟨childDegree,childRank⟩ := KeyDegree.total (atom 4 i right)
    have parentRank : Degree (atom 4 i (atom 3 left right)) degree := shape ▸ rank
    have lower := DistRank.targetBelow parentRank childRank
    obtain ⟨selected,below⟩ := fromResponse defined stable projectedPoint
      children.2 typed childRank projectedFalse projected
    exact ⟨selected,lt_of_le_of_lt below lower⟩
  · subst head tail
    exact (failed (Responds.selfAt actual response stable wf typed origin
      wa admitted aliasGraph node budget tailPoint)).elim

/-- The factory starts with a fixed genuine seed parent and a row of
the actual catalogue. Every window and value bound comes from Budget
before the table or Mask is selected. -/
theorem fromSeedFailure
    (defined : Definable₂ F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (budget : Budget minimumNodes rows queryNodes points)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (coverage : le points historyCut)
    (marked : mark seedP (atom 4 i body) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree r)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 4 i body) env) minimumNodes)
    (origin : Key.Graph (num 0) env (atom 4 i body) key)
    {head tail aliasEnv : M}
    (law : FiniteCut.Clause head tail)
    (row : FiniteCut.At rows head tail aliasEnv)
    (admitted : Assignment.Admissible (names h) aliasEnv)
    (aliasGraph : Key.Graph (num 0) aliasEnv head key)
    (failed : ¬ mark current tail aliasEnv) :
    ∃ selected : Minimum F h (prefixWitnessLimit queryNodes)
        minimumNodes historyCut current,
      lt selected.degree degree := by
  obtain ⟨witness,good,_⟩ := stable historyCut (le_refl historyCut)
  obtain ⟨⟨p,s,u,v,source,keep,_,_,_⟩,_⟩ := actual historyCut witness good
  have wf : WF body :=
    NormImages.wfAll (source.formed (.inl (keep.1 _ _ marked)))
  have inside : le minimumNodes historyCut :=
    le_trans budget.1 (le_trans budget.2.1 coverage)
  exact fromRuleFailure defined actual stable wf typed rank small inside origin
    (seedResponds actual budget marked rank within typed small)
    law admitted (budget.headPoint row) (le_refl _)
    (lt_of_lt_of_le (budget.tailPoint row) coverage) aliasGraph failed

#print axioms seedResponds
#print axioms fromRuleFailure
#print axioms fromSeedFailure
end LTF.RULES.RankTail.BoundedResponses
