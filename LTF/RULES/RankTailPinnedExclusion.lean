import LTF.RULES.RankTailPinnedTruth
import LTF.RULES.RankTailAtomicExclusion

/-! Finite negative-source exclusion from a response in the pinned
family. Response thresholds use its requested cut. The representing
Mask may have a larger actual cutoff; it is never required to satisfy
the pinned family at that larger cutoff. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (NoNegativeBelow)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph positive negative historyCut current i body env degree key : M}

/-- Every actual representation of one sufficiently large pinned
table has the claimed negative safety below this fixed point bound.
No numerical bound on its Mask code is used. -/
theorem Responds.auxiliaryBound
    (response : Responds h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative historyCut current i body env)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit : M) :
    ∃ bound, ∀ cut fresh actual p s u v, le bound cut → le cut actual →
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph positive negative cut fresh →
      Mask h actual p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v actual fresh →
      ExtendibleTables.Prefix historyCut current fresh →
      NoNegativeBelow h pointLimit s key := by
  let valueLimit := prefixWitnessLimit pointLimit
  obtain ⟨threshold,allResponses⟩ := response.uniform valueLimit
  obtain ⟨sourceUpdates,sourceBound⟩ := nextValueBound env i valueLimit
  obtain ⟨aliasUpdates,aliasBound⟩ := nextBoxBound pointLimit pointLimit valueLimit
  let queryBound := pair (S (add body pointLimit)) (add sourceUpdates aliasUpdates)
  let bound := S (add threshold queryBound)
  refine ⟨bound,?_⟩
  intro cut fresh actual p s u v large above good source left right table matching
  have high : lt threshold cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right threshold queryBound) (lt_succ_self _)) large
  have room : le queryBound actual :=
    le_trans
      (le_trans
        (le_trans (le_add_left threshold queryBound) (.inl (lt_succ_self _))) large)
      above
  intro j other otherEnv small otherTyped origin denied
  have binders := Patch.sameBinder root origin
  subst j
  have otherWF : WF other := NormImages.wfAll (source.formed (.inr denied))
  obtain ⟨otherRank,otherDegree⟩ := KeyDegree.total (atom 4 i other)
  have equalRank := Key.measureCoincide (RawTree.wfAllIntro i wf)
    root origin rank otherDegree
  have sameDegree : Degree (atom 4 i other) degree := equalRank.symm ▸ otherDegree
  obtain ⟨value,domain,selected,otherUpdate,otherNext,forced⟩ :=
    ((source (atom 4 i other) otherEnv (.inr denied)).2.2.2
      i other degree rfl sameDegree).2 denied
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
  have firstSmall : lt (pair body sourceUpdate) actual :=
    lt_of_lt_of_le (pair_lt_pair firstCode firstUpdate) room
  have secondSmall : lt (pair other otherUpdate) actual :=
    lt_of_lt_of_le (pair_lt_pair secondCode secondUpdate) room
  have yes : mark fresh body sourceUpdate :=
    allResponses cut high value smallValue domain sourceUpdate fresh sourceNext good matching
  have sourceTyped := Assignment.preserves admitted domain sourceNext.1
  have negativeTyped := Assignment.preserves otherTyped domain otherNext.1
  obtain ⟨bodyKey,sourceGraph,otherGraph⟩ :=
    _root_.LTF.RULES.RankTail.releaseHeads wf root origin sourceNext otherNext
  have otherYes : mark fresh other otherUpdate :=
    (table.2 body sourceUpdate other otherUpdate bodyKey firstSmall secondSmall
      wf otherWF sourceTyped negativeTyped sourceGraph otherGraph).mp yes
  exact (table.forces negativeTyped secondSmall
    (FiniteMarked.TailForces.onHigher forced within left right)).mp otherYes

/-- The same actual pinned continuation supplies every previous
family field and negative safety for this additional responding key.
Safety applies to every actual representation of its table. -/
theorem Responds.safeContinuation
    (response : Responds h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative historyCut current i body env)
    (stable : ExtendibleTables.Extendible
      (Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph positive negative) historyCut current)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) degree) (within : le degree r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit requested : M) :
    ∃ cut fresh, le requested cut ∧ le historyCut cut ∧
      Family h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph positive negative cut fresh ∧
      ExtendibleTables.Prefix historyCut current fresh ∧
      ExtendibleTables.Extendible
        (Family h r seedP seedS k old l base rows goalCut columns q chosen
          keyCut limit graph positive negative) cut fresh ∧
      ∀ actual p s u v, le cut actual → Mask h actual p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        GlobalFiniteTable h u v actual fresh →
        NoNegativeBelow h pointLimit s key := by
  obtain ⟨bound,ready⟩ :=
    response.auxiliaryBound wf admitted rank within root pointLimit
  obtain ⟨cut,fresh,after,above,good,matching,continued⟩ :=
    continueAt stable (add requested bound)
  have large : le bound cut := le_trans (le_add_left requested bound) after
  refine ⟨cut,fresh,le_trans (le_add_right requested bound) after,above,
    good,matching,continued,?_⟩
  intro actual p s u v room source left right table
  exact ready cut fresh actual p s u v large room good source left right table matching

#print axioms Responds.auxiliaryBound
#print axioms Responds.safeContinuation
end LTF.RULES.RankTail.FiniteRefutation.Pinned
