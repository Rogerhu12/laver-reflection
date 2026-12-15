import LTF.RULES.RankTailBoundedMinimum
import LTF.RULES.RankTailOwnResponses
import LTF.RULES.DistRank

/-! Distribution preserves the same fixed range of actual values.
Instantiation and self-instantiation additionally consume the real
lookup bound of the queried major point. No finite response is
promoted to an unbounded own-cofinal assertion. -/
namespace LTF.RULES.RankTail.BoundedResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS values nodes anchor initial historyCut current
  i a b e f key : M}

theorem Responds.alias
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h values historyCut current i a e)
    (wa : WF a) (wb : WF b)
    (firstTyped : Assignment.Admissible (names h) e)
    (secondTyped : Assignment.Admissible (names h) f)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) f (atom 4 i b) key) :
    Responds F h values historyCut current i b f := by
  intro value updated below domain next
  obtain ⟨sourceUpdate,oldNext⟩ := Choice.nextExists e i value
  obtain ⟨bodyKey,leftGraph,rightGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wa first second oldNext next
  exact RelativeResponses.EventuallyTrue.sameKey actual (source value sourceUpdate below domain oldNext) wa wb
    (Assignment.preserves firstTyped domain oldNext.1)
    (Assignment.preserves secondTyped domain next.1) leftGraph rightGraph

theorem Responds.drop
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h values historyCut current i (atom 3 a b) e)
    (wa : WF a) (absent : Absent i a)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair a e) historyCut) (condition : mark current a e) :
    Responds F h values historyCut current i b e := by
  intro value updated below domain next
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨key,oldGraph⟩ := Key.total e a (num 0)
  obtain ⟨newKey,newGraph⟩ := Key.total updated a (num 0)
  have same := Key.absentChange wa absent next.1 oldGraph newGraph
  have minor : RelativeResponses.EventuallyTrue F historyCut current a updated :=
    RelativeResponses.EventuallyTrue.sameKey actual (RelativeResponses.EventuallyTrue.ofPrefix small condition) wa wa typed updatedTyped
      oldGraph (same.symm ▸ newGraph)
  exact RelativeResponses.EventuallyTrue.implication actual (source value updated below domain next) minor updatedTyped

theorem Minimum.distribution
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor) {cut table j a b env : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (wa : WF a) (wb : WF b) (absent : Absent j a)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair (atom 3 a (atom 4 j b)) env) cut)
    (aliasGraph : Key.Graph (num 0) env (atom 4 j (atom 3 a b)) selected.key) :
    mark table (atom 3 a (atom 4 j b)) env := by
  have binders := Patch.sameBinder selected.graph aliasGraph
  subst j
  apply (RelativeResponses.prefixImplication actual stable typed small).mpr
  intro condition
  apply Classical.byContradiction
  intro denied
  obtain ⟨left,right,targetKey,shape,rootTarget,aliasTarget⟩ :=
    Conditional.rightHead selected.graph aliasGraph
  have children : WF left ∧ WF right :=
    DistFresh.wfImpChildren (shape ▸ selected.formed)
  have rightBelow : lt right selected.body := by
    rw [shape]
    exact Choice.rightSmall 3 left right
  have targetSmall : lt (pair (atom 4 selected.binder right) selected.env) nodes :=
    MultiArchiveMax.pointSmall (.inl (Conditional.headSmall selected.binder rightBelow))
      selected.small

  have conditionSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.leftSmall 3 a (atom 4 selected.binder b))) small
  have aliasSmall := MultiArchiveMax.pointSmall
    (.inl (Choice.rightSmall 3 a (atom 4 selected.binder b))) small
  have sourceGraph : Key.Graph (num 0) selected.env
      (atom 4 selected.binder (atom 3 left right)) selected.key :=
    shape ▸ selected.graph
  have moved := Responds.after selected.response above history
  have originalResponse : Responds F h values cut table
      selected.binder (atom 3 left right) selected.env := shape ▸ moved
  have displayed := Responds.alias actual originalResponse
    (RawTree.wfImpIntro children.1 children.2) (RawTree.wfImpIntro wa wb)
    selected.typed typed sourceGraph aliasGraph
  have dropped := Responds.drop actual displayed wa absent typed conditionSmall condition
  have targetResponse := Responds.alias actual dropped wb children.2
    typed selected.typed aliasTarget rootTarget
  obtain ⟨degree,rank⟩ := KeyDegree.total (atom 4 selected.binder right)
  have parentRank : Degree
      (atom 4 selected.binder (atom 3 left right)) selected.degree :=
    shape ▸ selected.rank
  have lower := DistRank.targetBelow parentRank rank

  have before : mark initial (atom 4 selected.binder right) selected.env :=
    Minimum.lowerTrue selected above history stable targetSmall
      children.2 selected.typed rank lower targetResponse
  have rootHistory : ExtendibleTables.Prefix anchor initial table :=
    selected.matching.trans (history.restrict selected.above)
  have targetAtBase := lt_of_lt_of_le targetSmall room
  have current : mark table (atom 4 selected.binder right) selected.env :=
    (rootHistory _ targetAtBase).mp before
  exact denied ((RelativeResponses.prefixCoherent actual stable
    (RawTree.wfAllIntro selected.binder children.2)
    (RawTree.wfAllIntro selected.binder wb) selected.typed typed
    (lt_of_lt_of_le targetAtBase (le_trans selected.above above))
    aliasSmall rootTarget aliasTarget).mp current)

theorem Minimum.clause
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor) {cut table head tail env queryNodes : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (law : FiniteCut.Clause head tail)
    (typed : Assignment.Admissible (names h) env)
    (node : lt (pair head env) queryNodes)
    (budget : le (prefixWitnessLimit queryNodes) values)
    (small : lt (pair tail env) cut)
    (aliasGraph : Key.Graph (num 0) env head selected.key) :
    mark table tail env := by
  have response := Responds.after selected.response above history
  rcases law with ⟨j,y,a,headEqual,wf,safe,sub⟩ |
    ⟨j,a,b,headEqual,tailEqual,wa,wb,absent⟩ |
    ⟨j,a,headEqual,tailEqual,wf⟩
  · subst head
    exact Responds.instanceAt actual response stable selected.formed selected.typed
      selected.graph wf safe sub typed aliasGraph node budget small
  · subst head tail
    exact Minimum.distribution actual selected room above history stable
      wa wb absent typed small aliasGraph
  · subst head tail
    exact Responds.selfAt actual response stable selected.formed selected.typed
      selected.graph wf typed aliasGraph node budget small

theorem Minimum.ownReady
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor) {cut table requested : M}
    (above : le selected.historyCut cut)
    (history : ExtendibleTables.Prefix selected.historyCut selected.history table)
    (stable : ExtendibleTables.Extendible F cut table)
    (box : le (pair requested requested) cut)
    (budget : le (prefixWitnessLimit (pair requested requested)) values) :
    OwnResponses.OwnReady h requested selected.key table := by
  intro head tail env hh ht he law typed aliasGraph
  exact Minimum.clause actual selected room above history stable law typed
    (pair_lt_pair hh he) budget (lt_of_lt_of_le (pair_lt_pair ht he) box) aliasGraph

/-- One genuine continuation supplies all requested own rows. Its
full input-family membership and its actual extendible prefix remain
available to the caller. -/
theorem Minimum.answer
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor) (requested : M)
    (budget : le (prefixWitnessLimit (pair requested requested)) values) :
    ∃ cut table, le requested cut ∧ le selected.historyCut cut ∧
      F cut table ∧
      ExtendibleTables.Prefix selected.historyCut selected.history table ∧
      ExtendibleTables.Extendible F cut table ∧
      OwnResponses.OwnReady h requested selected.key table := by
  let target := add requested (pair requested requested)
  let cut := add selected.historyCut target
  have above : le selected.historyCut cut := le_add_right selected.historyCut target
  obtain ⟨table,good,history,continued⟩ :=
    selected.stable.extend defined closed cut
  have targetRoom : le target cut := le_add_left selected.historyCut target
  have requestedRoom : le requested cut :=
    le_trans (le_add_right requested (pair requested requested)) targetRoom
  have box : le (pair requested requested) cut :=
    le_trans (le_add_left requested (pair requested requested)) targetRoom
  exact ⟨cut,table,requestedRoom,above,good,history,continued,
    Minimum.ownReady actual selected room above history continued box budget⟩

/-- The new own rows coexist with every old condition on one input
table at each cutoff covered by the fixed value budget. An existing batch
inside F is preserved, rather than replaced by another table. -/
theorem Minimum.coexists
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h values nodes anchor initial)
    (room : le nodes anchor) (requested : M)
    (budget : le (prefixWitnessLimit (pair requested requested)) values) :
    ∃ table, F requested table ∧
      OwnResponses.OwnReady h requested selected.key table := by
  obtain ⟨cut,table,above,_,good,_,_,own⟩ :=
    Minimum.answer defined closed actual selected room requested budget
  exact ⟨table,closed above good,own⟩


#print axioms Responds.alias
#print axioms Responds.drop
#print axioms Minimum.distribution
#print axioms Minimum.clause
#print axioms Minimum.ownReady
#print axioms Minimum.coexists
end LTF.RULES.RankTail.BoundedResponses
