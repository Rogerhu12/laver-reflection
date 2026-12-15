import LTF.RULES.RankTailProtectedCounter

/-! The higher-source branch has its own budget. It uses only the
fixed positive seed and the offending instance point. The chosen
lower-degree root may lie in a larger query window and is not used
to bound this branch's actual update. -/
namespace LTF.RULES.RankTail.Patch.Protected
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

private theorem headPoint {x a d e cut : M}
    (small : lt (pair (KeyTruth.instCode x a d) e) cut) :
    lt (pair (atom 4 x a) e) cut := by
  apply lt_trans _ small
  unfold KeyTruth.instCode pair
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_two (Choice.leftSmall 3 (atom 4 x a) d)) (zero_lt_succ _)

/-- The displayed target signs are precisely the higher alternative
of Protected.instanceFailure. No location or numeric bound of the
chosen root is needed here. -/
theorem higherAtBox (p cut bound : M)
    (covering : ∀ i a b e f,
      lt (pair (atom 4 i a) e) (S (add p cut)) →
      lt (pair (atom 4 i b) f) (S (add p cut)) →
      ∀ value, Choice.chart Tower.selector i b f value → ∀ left right,
        Next e i value left → Next f i value right →
        lt value (prefixWitnessLimit (S (add p cut))) ∧
        lt (pair a left) bound ∧ lt (pair b right) bound) :
    ∀ (P : M → Prop) h r chosen x y a d aliasEnv key q,
      WF a → Safe x y a → Subst x y a d →
      Assignment.Admissible (names h) aliasEnv →
      lt (pair (KeyTruth.instCode x a d) aliasEnv) cut →
      Key.Graph (num 0) aliasEnv (atom 4 x a) key →
      Degree (atom 4 x a) q → lt r q → Sources h p key →
      Patch.Read P d aliasEnv →
      ¬ Patch.Read (Terminal P h p r chosen) d aliasEnv →
      ∃ query : HigherCounter P h p r chosen bound
        (prefixWitnessLimit (S (add p cut))) x a aliasEnv y d,
        query.sourceRank = q := by
  let largeCut := S (add p cut)
  intro P h r chosen x y a d aliasEnv key q
    wfAlias safe sub admittedAlias smallRule other otherRank high
    sources oldTarget newFalse
  have inputRoom : le cut largeCut :=
    le_trans (le_add_left p cut) (.inl (lt_succ_self (add p cut)))
  have sourceRoom : le p largeCut :=
    le_trans (le_add_right p cut) (.inl (lt_succ_self (add p cut)))
  have otherSmall : lt (pair (atom 4 x a) aliasEnv) largeCut :=
    lt_of_lt_of_le (headPoint smallRule) inputRoom
  obtain ⟨c,sourceEnv,marked,wfSource,admittedSource,sourceGraph⟩ := sources
  obtain ⟨scope,protectedBody,shape,_,_⟩ := other.all
  have shaped : Key.Graph (num 0) sourceEnv c
      (atom 4 (Key.boundKey x) protectedBody) := shape ▸ sourceGraph
  obtain ⟨sourceBody,sourceScope,code,_,_⟩ := shaped.outputAll
  subst c
  have formed : WF sourceBody := NormImages.wfAll wfSource
  obtain ⟨sourceRank,degree⟩ := KeyDegree.total (atom 4 x sourceBody)
  have equalRanks := Key.measureCoincide wfSource sourceGraph other degree otherRank
  have higher : lt r sourceRank := equalRanks.symm ▸ high
  have sourceSmall : lt (pair (atom 4 x sourceBody) sourceEnv) largeCut :=
    lt_of_lt_of_le (Names.bit_lt marked) sourceRoom
  obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
  obtain ⟨updated,next⟩ := Choice.nextExists sourceEnv x value
  obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv x value
  have selected := Tower.available x a aliasEnv y value lookup
  have limits := covering x sourceBody a sourceEnv aliasEnv
    sourceSmall otherSmall value selected updated aliasUpdated next aliasNext
  obtain ⟨bodyKey,bodyGraph,targetGraph⟩ :=
    Patch.instantiateAlias formed wfAlias sourceGraph other safe sub lookup next
  have domain : names h value := admittedAlias y value lookup
  obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total sourceBody
  obtain ⟨targetRank,targetDegree⟩ := KeyDegree.total d
  have targetBelow := KeyDegree.substitutedBelow wfAlias safe sub otherRank targetDegree
  have targetMember : RankSlice.Family sourceRank d := by
    refine ⟨RawTree.substWF wfAlias sub,targetRank,targetDegree,?_⟩
    rwa [← equalRanks] at targetBelow
  refine ⟨{
    body := sourceBody
    sourceEnv := sourceEnv
    sourceRank := sourceRank
    sourceKey := key
    marked := marked
    formed := formed
    degree := degree
    higher := higher
    admittedSource := admittedSource
    headGraph := sourceGraph
    otherGraph := other
    query := {
      value := value
      updated := updated
      key := bodyKey
      lookup := lookup
      domain := domain
      valueSmall := limits.1
      next := next
      admitted := Assignment.preserves admittedSource domain next.1
      small := limits.2.1
      member := ⟨formed,bodyRank,bodyDegree,KeyDegree.forallBody formed degree bodyDegree⟩
      targetMember := targetMember
      bodyGraph := bodyGraph
      targetGraph := targetGraph
      falseBody := fun yes => newFalse
        ((Patch.readAt targetGraph).mpr ((Patch.readAt bodyGraph).mp yes))
      falseTarget := newFalse
    }
    trueBefore := (Patch.readAt bodyGraph).mpr ((Patch.readAt targetGraph).mp oldTarget)
  },equalRanks⟩


/-- Convenience form which chooses an actual query box. The planned
window consumer can instead use higherAtBox at its already selected bound. -/
theorem higherBox (p cut : M) :
    ∃ bound, ∀ (P : M → Prop) h r chosen x y a d aliasEnv key q,
      WF a → Safe x y a → Subst x y a d →
      Assignment.Admissible (names h) aliasEnv →
      lt (pair (KeyTruth.instCode x a d) aliasEnv) cut →
      Key.Graph (num 0) aliasEnv (atom 4 x a) key →
      Degree (atom 4 x a) q → lt r q → Sources h p key →
      Patch.Read P d aliasEnv →
      ¬ Patch.Read (Terminal P h p r chosen) d aliasEnv →
      ∃ query : HigherCounter P h p r chosen bound
        (prefixWitnessLimit (S (add p cut))) x a aliasEnv y d,
        query.sourceRank = q := by
  obtain ⟨bound,covering⟩ := queryBox (S (add p cut))
  exact ⟨bound,higherAtBox p cut bound covering⟩

#print axioms higherAtBox
#print axioms higherBox
end LTF.RULES.RankTail.Patch.Protected
