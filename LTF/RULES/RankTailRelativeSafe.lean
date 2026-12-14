import LTF.RULES.RankTailActualTruth
import LTF.RULES.RankTailResponseDirect

/-! Actual bounded safe continuations in the caller's fixed family.
The response is never transferred from an atomic family or a restricted
family to the larger non-atomic family. Every returned table and stable
history stays in the original F. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (NoNegativeBelow)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS k t i body env q key : M}

theorem Responds.auxiliaryBound
    (defined : Definable₂ F)
    (response : Responds F h k t i body env)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit : M) :
    ∃ bound, ∀ cut fresh p s u v, le bound cut → F cut fresh →
      Mask h cut p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v cut fresh →
      ExtendibleTables.Prefix k t fresh →
      NoNegativeBelow h pointLimit s key := by
  let valueLimit := prefixWitnessLimit pointLimit
  obtain ⟨threshold,allResponses⟩ := Responds.uniform defined response valueLimit
  obtain ⟨sourceUpdates,sourceBound⟩ := nextValueBound env i valueLimit
  obtain ⟨aliasUpdates,aliasBound⟩ := nextBoxBound pointLimit pointLimit valueLimit
  let queryBound := pair (S (add body pointLimit)) (add sourceUpdates aliasUpdates)
  let bound := S (add threshold queryBound)
  refine ⟨bound,?_⟩
  intro cut fresh p s u v large good source keep left right table matching
  have high : lt threshold cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right threshold queryBound) (lt_succ_self _)) large
  have room : le queryBound cut :=
    le_trans
      (le_trans (le_add_left threshold queryBound) (.inl (lt_succ_self _))) large
  intro j other otherEnv small otherTyped graph negative
  have binders := Patch.sameBinder root graph
  subst j
  have otherWF : WF other := NormImages.wfAll (source.formed (.inr negative))
  obtain ⟨otherRank,otherDegree⟩ := KeyDegree.total (atom 4 i other)
  have equalRank := Key.measureCoincide (RawTree.wfAllIntro i wf)
    root graph rank otherDegree
  have sameDegree : Degree (atom 4 i other) q := equalRank.symm ▸ otherDegree
  obtain ⟨value,domain,selected,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i other) otherEnv (.inr negative)).2.2.2
      i other q rfl sameDegree).2 negative
  have parts := sourcePointParts small
  have smallValue : lt value valueLimit :=
    lt_of_lt_of_le (selectorSmall selected)
      (witnessLimitBelow (.inl parts.2.2) (.inl parts.2.1))
  obtain ⟨sourceUpdate,sourceNext⟩ := Choice.nextExists env i value
  have firstUpdate : lt sourceUpdate (add sourceUpdates aliasUpdates) :=
    lt_of_lt_of_le (sourceBound value sourceUpdate smallValue sourceNext)
      (le_add_right sourceUpdates aliasUpdates)
  have secondUpdate : lt otherUpdate (add sourceUpdates aliasUpdates) :=
    lt_of_lt_of_le
      (aliasBound otherEnv i value otherUpdate parts.2.2 parts.1 smallValue otherNext)
      (le_add_left sourceUpdates aliasUpdates)
  have firstCode : lt body (S (add body pointLimit)) :=
    lt_of_le_of_lt (le_add_right body pointLimit) (lt_succ_self _)
  have secondCode : lt other (S (add body pointLimit)) :=
    lt_of_lt_of_le parts.2.1
      (le_trans (le_add_left body pointLimit) (.inl (lt_succ_self _)))
  have firstSmall : lt (pair body sourceUpdate) cut :=
    lt_of_lt_of_le (pair_lt_pair firstCode firstUpdate) room
  have secondSmall : lt (pair other otherUpdate) cut :=
    lt_of_lt_of_le (pair_lt_pair secondCode secondUpdate) room
  have yes : mark fresh body sourceUpdate :=
    allResponses cut high value smallValue domain sourceUpdate fresh sourceNext good matching
  have sourceTyped := Assignment.preserves admitted domain sourceNext.1
  have negativeTyped := Assignment.preserves otherTyped domain otherNext.1
  obtain ⟨bodyKey,sourceGraph,otherGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wf root graph sourceNext otherNext
  have otherYes : mark fresh other otherUpdate :=
    (table.2 body sourceUpdate other otherUpdate bodyKey firstSmall secondSmall
      wf otherWF sourceTyped negativeTyped sourceGraph otherGraph).mp yes
  exact (table.forces negativeTyped secondSmall
    (FiniteMarked.TailForces.onHigher forced within left right)).mp otherYes

private theorem directTailWF {head tail : M}
    (law : FiniteResponses.Direct head tail) : WF tail := by
  rcases law with ⟨x,y,a,_,wf,_,sub⟩ | ⟨x,a,_,rfl,wf⟩
  · exact RawTree.substWF wf sub
  · exact wf

theorem Responds.directBound
    (defined : Definable₂ F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (response : Responds F h k t i body env)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit : M)
    (rootSmall : lt (pair (atom 4 i body) env) pointLimit) :
    ∃ bound, ∀ cut fresh, le bound cut →
      F cut fresh →
      ExtendibleTables.Prefix k t fresh →
      ∀ head tail otherEnv, FiniteResponses.Direct head tail →
        Assignment.Admissible (names h) otherEnv →
        lt (pair head otherEnv) pointLimit →
        lt (pair tail otherEnv) pointLimit →
        Key.Graph (num 0) otherEnv head key → mark fresh tail otherEnv := by
  obtain ⟨threshold,allResponses⟩ := Responds.uniform defined response (prefixWitnessLimit pointLimit)
  obtain ⟨queryBound,box⟩ := queryBox pointLimit
  let bound := S (add threshold (add queryBound pointLimit))
  refine ⟨bound,?_⟩
  intro cut fresh large good matching head tail otherEnv law typed headSmall tailSmall graph
  have high : lt threshold cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right threshold (add queryBound pointLimit))
        (lt_succ_self _)) large
  have afterQueries : le (add queryBound pointLimit) cut :=
    le_trans
      (le_trans (le_add_left threshold (add queryBound pointLimit))
        (.inl (lt_succ_self _))) large
  have queryRoom : le queryBound cut :=
    le_trans (le_add_right queryBound pointLimit) afterQueries
  have pointRoom : le pointLimit cut :=
    le_trans (le_add_left queryBound pointLimit) afterQueries
  obtain ⟨value,updated,bodyKey,domain,valueSmall,next,bodySmall,bodyGraph,targetGraph⟩ :=
    ResponseDrop.directQuery wf root law typed graph box rootSmall headSmall
  have yes : mark fresh body updated :=
    allResponses cut high value valueSmall domain updated fresh next good matching
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := (actual _ _ good).1
  exact (table.2 body updated tail otherEnv bodyKey
    (lt_of_lt_of_le bodySmall queryRoom) (lt_of_lt_of_le tailSmall pointRoom)
    wf (directTailWF law) (Assignment.preserves admitted domain next.1) typed
    bodyGraph targetGraph).mp yes

/-- One actual continuation retains the caller's family, atomic
correctness, the entire old history, and future extendibility. The
same Mask has no bounded negative source at the responding key and
all bounded direct tails are true in that very table. -/
theorem Responds.directSafeContinuation
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (response : Responds F h k t i body env)
    (stable : ExtendibleTables.Extendible F k t)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit requested : M)
    (rootSmall : lt (pair (atom 4 i body) env) pointLimit) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧ F cut fresh ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧ AtomicResponses.AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible F cut fresh ∧
      NoNegativeBelow h pointLimit s key ∧
      ∀ head tail otherEnv, FiniteResponses.Direct head tail →
        Assignment.Admissible (names h) otherEnv →
        lt (pair head otherEnv) pointLimit →
        lt (pair tail otherEnv) pointLimit →
        Key.Graph (num 0) otherEnv head key → mark fresh tail otherEnv := by
  obtain ⟨safeBound,safeReady⟩ :=
    Responds.auxiliaryBound defined response wf admitted rank within root pointLimit
  obtain ⟨directBound,directReady⟩ :=
    Responds.directBound defined actual response wf admitted root pointLimit rootSmall
  let cut := add k (add requested (add safeBound directBound))
  have above : le k cut := le_add_right k _
  have rest : le (add requested (add safeBound directBound)) cut := le_add_left k _
  have after : le requested cut := le_trans (le_add_right requested _) rest
  have bounds : le (add safeBound directBound) cut :=
    le_trans (le_add_left requested _) rest
  have safeRoom : le safeBound cut := le_trans (le_add_right safeBound directBound) bounds
  have directRoom : le directBound cut := le_trans (le_add_left safeBound directBound) bounds
  obtain ⟨fresh,good,matching,continued⟩ :=
    ExtendibleTables.Extendible.extend defined closed stable cut
  obtain ⟨represented,atoms⟩ := actual cut fresh good
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := represented
  exact ⟨cut,fresh,p,s,u,v,after,above,good,source,keep,left,right,table,atoms,
    matching,continued,
    safeReady cut fresh p s u v safeRoom good source keep left right table matching,
    directReady cut fresh directRoom good matching⟩

#print axioms Responds.auxiliaryBound
#print axioms Responds.directBound
#print axioms Responds.directSafeContinuation
end LTF.RULES.RankTail.RelativeResponses
