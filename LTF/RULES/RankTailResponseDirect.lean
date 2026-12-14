import LTF.RULES.RankTailResponseDrop

/-! A single future response answers the entire bounded batch of
direct clauses belonging to a continuation-stable universal key.
The queried tails may lie beyond the old prefix. The original prefix
is used only in the proven eventual response property. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i body env key : M}

private theorem directTailWF {head tail : M}
    (law : FiniteResponses.Direct head tail) : WF tail := by
  rcases law with ⟨x,y,a,_,wf,_,sub⟩ | ⟨x,a,_,rfl,wf⟩
  · exact RawTree.substWF wf sub
  · exact wf

theorem Responds.directBound
    (response : Responds h r seedP seedS k t i body env)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit : M)
    (rootSmall : lt (pair (atom 4 i body) env) pointLimit) :
    ∃ bound, ∀ cut fresh, le bound cut →
      Family h r seedP seedS cut fresh →
      ExtendibleTables.Prefix k t fresh →
      ∀ head tail otherEnv, FiniteResponses.Direct head tail →
        Assignment.Admissible (names h) otherEnv →
        lt (pair head otherEnv) pointLimit →
        lt (pair tail otherEnv) pointLimit →
        Key.Graph (num 0) otherEnv head key → mark fresh tail otherEnv := by
  obtain ⟨threshold,allResponses⟩ := response.uniform (prefixWitnessLimit pointLimit)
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
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good
  exact (table.2 body updated tail otherEnv bodyKey
    (lt_of_lt_of_le bodySmall queryRoom) (lt_of_lt_of_le tailSmall pointRoom)
    wf (directTailWF law) (Assignment.preserves admitted domain next.1) typed
    bodyGraph targetGraph).mp yes

/-- The one chosen actual continuation simultaneously has every
bounded direct tail true and no bounded negative universal source
with the selected key. Its later support may be entirely new. -/
theorem Responds.directSafeContinuation
    {q : M}
    (response : Responds h r seedP seedS k t i body env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : KeyDegree.Degree (atom 4 i body) q) (within : le q r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit requested : M)
    (rootSmall : lt (pair (atom 4 i body) env) pointLimit) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh ∧
      NoNegativeBelow h pointLimit s key ∧
      ∀ head tail otherEnv, FiniteResponses.Direct head tail →
        Assignment.Admissible (names h) otherEnv →
        lt (pair head otherEnv) pointLimit →
        lt (pair tail otherEnv) pointLimit →
        Key.Graph (num 0) otherEnv head key → mark fresh tail otherEnv := by
  obtain ⟨bound,ready⟩ := response.directBound wf admitted root pointLimit rootSmall
  obtain ⟨cut,fresh,p,s,u,v,after,above,source,keep,left,right,table,matching,continued,safe⟩ :=
    response.safeContinuation stable wf admitted rank within root pointLimit (add requested bound)
  have large : le bound cut := le_trans (le_add_left requested bound) after
  exact ⟨cut,fresh,p,s,u,v,le_trans (le_add_right requested bound) after,above,
    source,keep,left,right,table,matching,continued,safe,
    ready cut fresh large ⟨p,s,u,v,source,keep,left,right,table⟩ matching⟩

#print axioms Responds.directBound
#print axioms Responds.directSafeContinuation
end LTF.RULES.RankTail.ResponsePrefixes
