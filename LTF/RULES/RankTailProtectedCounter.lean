import LTF.RULES.RankTailProtectedPatch
import LTF.RULES.RankTailInstCounter

/-! The protected critical patch exposes actual lower-body queries.
A nonchosen broken instance is traced to a positive source marker,
at its own source assignment. The same new Boolean reading is false
on that strictly lower body; the old reading was true there. -/
namespace LTF.RULES.RankTail.Patch.Protected
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF Safe Subst)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]

private theorem pointBelow {c d e cut : M} (child : lt c d)
    (small : lt (pair d e) cut) : lt (pair c e) cut := by
  apply lt_trans _ small
  unfold pair
  exact mul_lt_mul_of_pos_right (pow_lt_pow_two child) (zero_lt_succ _)

structure HigherCounter (P : M → Prop)
    (h p r chosen bound witnessBound x a aliasEnv y target : M) where
  body : M
  sourceEnv : M
  sourceRank : M
  sourceKey : M
  marked : mark p (atom 4 x body) sourceEnv
  formed : WF body
  degree : Degree (atom 4 x body) sourceRank
  higher : lt r sourceRank
  admittedSource : Assignment.Admissible (names h) sourceEnv
  headGraph : Key.Graph (num 0) sourceEnv (atom 4 x body) sourceKey
  otherGraph : Key.Graph (num 0) aliasEnv (atom 4 x a) sourceKey
  query : Patch.InstanceCounter (Terminal P h p r chosen)
    h sourceRank bound witnessBound x body sourceEnv aliasEnv y target
  trueBefore : Patch.Read P body query.updated

/-- The source-mask code and the raw-rule prefix determine the budget
before the candidate reading, offending rule, or countervalue. -/
theorem counterBox (p cut : M) :
    ∃ bound, ∀ (P : M → Prop), Definable P →
      ∀ h r i body rootEnv x y a d aliasEnv chosen,
      WF body → Degree (atom 4 i body) r →
      Key.Graph (num 0) rootEnv (atom 4 i body) chosen →
      WF a → Safe x y a → Subst x y a d →
      Assignment.Admissible (names h) rootEnv →
      Assignment.Admissible (names h) aliasEnv →
      lt (pair (atom 4 i body) rootEnv) cut →
      lt (pair (KeyTruth.instCode x a d) aliasEnv) cut →
      Patch.Read P (KeyTruth.instCode x a d) aliasEnv →
      ¬ Patch.Read (Terminal P h p r chosen) (KeyTruth.instCode x a d) aliasEnv →
      (Nonempty (Patch.InstanceCounter P h r bound
        (prefixWitnessLimit (S (add p cut))) i body rootEnv aliasEnv y d)) ∨
      (Nonempty (HigherCounter P h p r chosen bound
        (prefixWitnessLimit (S (add p cut))) x a aliasEnv y d)) := by
  let largeCut := S (add p cut)
  obtain ⟨bound,bounded⟩ := queryBox largeCut
  refine ⟨bound,?_⟩
  intro P predicate h r i body rootEnv x y a d aliasEnv chosen
    wfRoot rank root wfAlias safe sub admittedRoot admittedAlias
    smallRoot smallRule old failed
  have inputRoom : le cut largeCut :=
    le_trans (le_add_left p cut) (.inl (lt_succ_self (add p cut)))
  have sourceRoom : le p largeCut :=
    le_trans (le_add_right p cut) (.inl (lt_succ_self (add p cut)))
  have rootSmall := lt_of_lt_of_le smallRoot inputRoom
  have otherSmall : lt (pair (atom 4 x a) aliasEnv) largeCut :=
    lt_of_lt_of_le (pointBelow (Choice.leftSmall 3 (atom 4 x a) d) smallRule) inputRoom
  rcases instanceFailure predicate (RawTree.wfAllIntro i wfRoot) rank root
      wfAlias safe sub old failed with chosenFailure | higherFailure
  · obtain ⟨other,targetMember,falseTarget⟩ := chosenFailure
    have binders := Patch.sameBinder root other
    subst x
    obtain ⟨value,lookup⟩ := Diagonal.existsLookup aliasEnv y
    obtain ⟨updated,next⟩ := Choice.nextExists rootEnv i value
    obtain ⟨aliasUpdated,aliasNext⟩ := Choice.nextExists aliasEnv i value
    have selected := Tower.available i a aliasEnv y value lookup
    have limits := bounded i body a rootEnv aliasEnv
      rootSmall otherSmall value selected updated aliasUpdated next aliasNext
    obtain ⟨key,bodyGraph,targetGraph⟩ :=
      Patch.instantiateAlias wfRoot wfAlias root other safe sub lookup next
    have domain : names h value := admittedAlias y value lookup
    obtain ⟨s,bodyRank⟩ := KeyDegree.total body
    refine .inl ⟨{
      value := value
      updated := updated
      key := key
      lookup := lookup
      domain := domain
      valueSmall := limits.1
      next := next
      admitted := Assignment.preserves admittedRoot domain next.1
      small := limits.2.1
      member := ⟨wfRoot,s,bodyRank,KeyDegree.forallBody wfRoot rank bodyRank⟩
      targetMember := targetMember
      bodyGraph := bodyGraph
      targetGraph := targetGraph
      falseBody := fun yes => falseTarget
        ((Patch.readAt targetGraph).mpr ((Patch.readAt bodyGraph).mp yes))
      falseTarget := falseTarget
    }⟩
  · obtain ⟨headKey,headRank,other,otherRank,high,sources,oldTarget,newFalse⟩ := higherFailure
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
    have limits := bounded x sourceBody a sourceEnv aliasEnv
      sourceSmall otherSmall value selected updated aliasUpdated next aliasNext
    obtain ⟨key,bodyGraph,targetGraph⟩ :=
      Patch.instantiateAlias formed wfAlias sourceGraph other safe sub lookup next
    have domain : names h value := admittedAlias y value lookup
    obtain ⟨bodyRank,bodyDegree⟩ := KeyDegree.total sourceBody
    obtain ⟨targetRank,targetDegree⟩ := KeyDegree.total d
    have targetBelow := KeyDegree.substitutedBelow wfAlias safe sub otherRank targetDegree
    have targetMember : RankSlice.Family sourceRank d := by
      refine ⟨RawTree.substWF wfAlias sub,targetRank,targetDegree,?_⟩
      rwa [← equalRanks] at targetBelow
    refine .inr ⟨{
      body := sourceBody
      sourceEnv := sourceEnv
      sourceRank := sourceRank
      sourceKey := headKey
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
        key := key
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
    }⟩

#print axioms counterBox
end LTF.RULES.RankTail.Patch.Protected
