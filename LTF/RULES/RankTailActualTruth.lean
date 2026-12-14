import LTF.RULES.RankTailRelativeResponse
import LTF.RULES.RankTailAtomicTruth

/-! Response operations for an arbitrary fixed family of actual
atomic tables. A projected subfamily retains its own response
predicate throughout; it is not enlarged to the original family. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst Absent)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS historyCut current i a b c e f key : M}

theorem EventuallyTrue.sameKey
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : EventuallyTrue F historyCut current a e)
    (wa : WF a) (wb : WF b)
    (firstTyped : Assignment.Admissible (names h) e)
    (secondTyped : Assignment.Admissible (names h) f)
    (first : Key.Graph (num 0) e a key)
    (second : Key.Graph (num 0) f b key) :
    EventuallyTrue F historyCut current b f := by
  obtain ⟨bound,ready⟩ := source
  let pointBound := S (add (pair a e) (pair b f))
  refine ⟨add bound pointBound,?_⟩
  intro cut fresh large good matching
  have above : le bound cut := le_trans (le_add_right bound pointBound) large
  have points : le pointBound cut := le_trans (le_add_left bound pointBound) large
  have leftSmall : lt (pair a e) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right (pair a e) (pair b f)) (lt_succ_self _)) points
  have rightSmall : lt (pair b f) cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_left (pair a e) (pair b f)) (lt_succ_self _)) points
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  exact (table.2 a e b f key leftSmall rightSmall wa wb firstTyped secondTyped
    first second).mp
    (ready cut fresh above good matching)

theorem EventuallyTrue.implication
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (major : EventuallyTrue F historyCut current (atom 3 a b) e)
    (minor : EventuallyTrue F historyCut current a e)
    (typed : Assignment.Admissible (names h) e) :
    EventuallyTrue F historyCut current b e := by
  obtain ⟨first,firstReady⟩ := major
  obtain ⟨second,secondReady⟩ := minor
  let pointBound := S (pair (atom 3 a b) e)
  refine ⟨add first (add second pointBound),?_⟩
  intro cut fresh large good matching
  have firstBound : le first cut :=
    le_trans (le_add_right first (add second pointBound)) large
  have rest : le (add second pointBound) cut :=
    le_trans (le_add_left first (add second pointBound)) large
  have secondBound : le second cut := le_trans (le_add_right second pointBound) rest
  have pointSmall : lt (pair (atom 3 a b) e) cut :=
    lt_of_lt_of_le (lt_succ_self _) (le_trans (le_add_left second pointBound) rest)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  exact (ConditionalResponses.tableImplication table typed pointSmall).mp
    (firstReady cut fresh firstBound good matching)
    (secondReady cut fresh secondBound good matching)

theorem Responds.alias
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h historyCut current i a e)
    (wa : WF a) (wb : WF b)
    (firstTyped : Assignment.Admissible (names h) e)
    (secondTyped : Assignment.Admissible (names h) f)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    (second : Key.Graph (num 0) f (atom 4 i b) key) :
    Responds F h historyCut current i b f := by
  intro value updated domain next
  obtain ⟨sourceUpdate,oldNext⟩ := Choice.nextExists e i value
  obtain ⟨bodyKey,leftGraph,rightGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wa first second oldNext next
  exact EventuallyTrue.sameKey actual (source value sourceUpdate domain oldNext) wa wb
    (Assignment.preserves firstTyped domain oldNext.1)
    (Assignment.preserves secondTyped domain next.1) leftGraph rightGraph

theorem Responds.drop
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h historyCut current i (atom 3 a b) e)
    (wa : WF a) (absent : Absent i a)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair a e) historyCut) (condition : mark current a e) :
    Responds F h historyCut current i b e := by
  intro value updated domain next
  have updatedTyped := Assignment.preserves typed domain next.1
  obtain ⟨key,oldGraph⟩ := Key.total e a (num 0)
  obtain ⟨newKey,newGraph⟩ := Key.total updated a (num 0)
  have same := Key.absentChange wa absent next.1 oldGraph newGraph
  have minor : EventuallyTrue F historyCut current a updated :=
    EventuallyTrue.sameKey actual (EventuallyTrue.ofPrefix small condition) wa wa typed updatedTyped
      oldGraph (same.symm ▸ newGraph)
  exact EventuallyTrue.implication actual (source value updated domain next) minor updatedTyped

theorem prefixCoherent
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (wa : WF a) (wb : WF b)
    (firstTyped : Assignment.Admissible (names h) e)
    (secondTyped : Assignment.Admissible (names h) f)
    (firstSmall : lt (pair a e) historyCut) (secondSmall : lt (pair b f) historyCut)
    (first : Key.Graph (num 0) e a key)
    (second : Key.Graph (num 0) f b key) :
    mark current a e ↔ mark current b f := by
  obtain ⟨fresh,good,matching⟩ := stable historyCut (le_refl historyCut)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  exact (matching (pair a e) firstSmall).trans
    ((table.2 a e b f key firstSmall secondSmall wa wb
      firstTyped secondTyped first second).trans (matching (pair b f) secondSmall).symm)

theorem prefixImplication
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (typed : Assignment.Admissible (names h) e)
    (small : lt (pair (atom 3 a b) e) historyCut) :
    mark current (atom 3 a b) e ↔ (mark current a e → mark current b e) := by
  obtain ⟨fresh,good,matching⟩ := stable historyCut (le_refl historyCut)
  obtain ⟨p,s,u,v,mask,keep,left,right,table⟩ := (actual _ _ good).1
  have leftSmall := MultiArchiveMax.pointSmall (.inl (Choice.leftSmall 3 a b)) small
  have rightSmall := MultiArchiveMax.pointSmall (.inl (Choice.rightSmall 3 a b)) small
  exact (matching (pair (atom 3 a b) e) small).trans
    ((ConditionalResponses.tableImplication table typed small).trans
      (imp_congr (matching (pair a e) leftSmall).symm
        (matching (pair b e) rightSmall).symm))

theorem Responds.instanceAt
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h historyCut current i a e)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (wa : WF a) (typed : Assignment.Admissible (names h) e)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    {j y d result env : M}
    (wf : WF d) (safe : Safe j y d) (sub : Subst j y d result)
    (admitted : Assignment.Admissible (names h) env)
    (second : Key.Graph (num 0) env (atom 4 j d) key)
    (small : lt (pair result env) historyCut) : mark current result env := by
  have binders := Patch.sameBinder first second
  subst j
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env y
  have domain : names h value := admitted y value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists e i value
  obtain ⟨bodyKey,bodyGraph,resultGraph⟩ :=
    Patch.instantiateAlias wa wf first second safe sub lookup next
  exact EventuallyTrue.atPrefix stable
    (EventuallyTrue.sameKey actual (source value updated domain next) wa (RawTree.substWF wf sub)
      (Assignment.preserves typed domain next.1) admitted bodyGraph resultGraph) small

theorem Responds.selfAt
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (source : Responds F h historyCut current i a e)
    (stable : ExtendibleTables.Extendible F historyCut current)
    (wa : WF a) (typed : Assignment.Admissible (names h) e)
    (first : Key.Graph (num 0) e (atom 4 i a) key)
    {j d env : M}
    (wf : WF d) (admitted : Assignment.Admissible (names h) env)
    (second : Key.Graph (num 0) env (atom 4 j d) key)
    (small : lt (pair d env) historyCut) : mark current d env := by
  have binders := Patch.sameBinder first second
  subst j
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup env i
  have domain : names h value := admitted i value lookup
  obtain ⟨updated,next⟩ := Choice.nextExists e i value
  have own : Assignment.Change env i value env :=
    ⟨lookup,fun _ _ _ read => read⟩
  obtain ⟨scope,protectedKey,header,adds,bodyGraph⟩ := first.all
  have other : Key.Graph (num 0) env (atom 4 i d)
      (atom 4 (Key.boundKey i) protectedKey) := by
    rw [header] at second
    exact second
  obtain ⟨otherBody,otherScope,shape,otherAdds,otherGraph⟩ := other.outputAll
  have bodies : d = otherBody := (pair_inj (pair_inj (pair_inj shape).2).2).1
  subst otherBody
  have moved := otherGraph.changeScope
    (fun n => (otherAdds n).trans (adds n).symm)
  obtain ⟨bodyKey,updatedGraph⟩ := Key.total updated a (num 0)
  obtain ⟨otherKey,aliasGraph⟩ := Key.total env d (num 0)
  have same := Key.release wa adds next.1 own bodyGraph moved updatedGraph aliasGraph
  exact EventuallyTrue.atPrefix stable
    (EventuallyTrue.sameKey actual (source value updated domain next) wa wf
      (Assignment.preserves typed domain next.1) admitted updatedGraph
      (same.symm ▸ aliasGraph)) small
#print axioms EventuallyTrue.sameKey
#print axioms Responds.alias
#print axioms Responds.drop
#print axioms Responds.instanceAt
#print axioms Responds.selfAt
end LTF.RULES.RankTail.RelativeResponses
