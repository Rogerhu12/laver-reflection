import LTF.RULES.RankTailResponseTruth
import LTF.RULES.RankTailWindowSources

/-! Safety of the auxiliary negative sources in one actual response.
A fixed point window determines the selector range. The response
thresholds and both least-update bounds are then collected before
the responding Mask is chosen; its support codes never enter the
budget. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i body env q key limit s : M}

def NoNegativeBelow (h limit s key : M) :=
  ∀ j other otherEnv,
    lt (pair (atom 4 j other) otherEnv) limit →
    Assignment.Admissible (names h) otherEnv →
    Key.Graph (num 0) otherEnv (atom 4 j other) key →
    ¬ mark s (atom 4 j other) otherEnv

/-- One internal threshold covers every domain value in the specified
range and every actual continuation beyond that threshold. -/
theorem Responds.uniform
    (response : Responds h r seedP seedS k t i body env) (valueLimit : M) :
    ∃ threshold, ∀ cut, lt threshold cut → ∀ value, lt value valueLimit →
      names h value → ∀ updated fresh, Next env i value updated →
        Family h r seedP seedS cut fresh →
        ExtendibleTables.Prefix k t fresh → mark fresh body updated := by
  let P := fun value cut =>
    names h value → ∀ updated fresh, Next env i value updated →
      Family h r seedP seedS cut fresh →
      ExtendibleTables.Prefix k t fresh → mark fresh body updated
  have defined : Definable₂ P := by
    unfold Definable₂ P
    repeat' first
      | apply app₁ (Tower.defined h)
      | apply app₂ (_root_.LTF.RULES.RankTail.nextValueDefined env i)
      | apply app₂ (familyDefined h r seedP seedS)
      | apply app₂ (ExtendibleTables.prefixDefined k)
      | apply dp_mark
      | apply dt_var
      | apply dt_const
      | apply dp_imp
      | apply dp_all
  have every (value : M) : Cutoff.Large (P value) := by
    by_cases domain : names h value
    · obtain ⟨updated,next⟩ := Choice.nextExists env i value
      obtain ⟨bound,ready⟩ := response value updated domain next
      refine ⟨bound,?_⟩
      intro cut higher _ other fresh step good matching
      have same : other = updated := Choice.nextUnique step next
      subst other
      exact ready cut fresh (le_of_lt higher) good matching
    · exact ⟨num 0,fun _ _ yes => (domain yes).elim⟩
  exact Cutoff.collect valueLimit P defined every

/-- Every representation of a sufficiently large actual Family
table has the claimed negative-source safety in this fixed window.
The source need not be one of the fixed seed's marks. -/
theorem Responds.auxiliaryBound
    (response : Responds h r seedP seedS k t i body env)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit : M) :
    ∃ bound, ∀ cut fresh p s u v, le bound cut →
      Mask h cut p s → Free.Includes seedP seedS p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v cut fresh →
      ExtendibleTables.Prefix k t fresh →
      NoNegativeBelow h pointLimit s key := by
  let valueLimit := prefixWitnessLimit pointLimit
  obtain ⟨threshold,allResponses⟩ := response.uniform valueLimit
  obtain ⟨sourceUpdates,sourceBound⟩ := nextValueBound env i valueLimit
  obtain ⟨aliasUpdates,aliasBound⟩ := nextBoxBound pointLimit pointLimit valueLimit
  let queryBound := pair (S (add body pointLimit)) (add sourceUpdates aliasUpdates)
  let bound := S (add threshold queryBound)
  refine ⟨bound,?_⟩
  intro cut fresh p s u v large source keep left right table matching
  have high : lt threshold cut :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right threshold queryBound) (lt_succ_self _)) large
  have room : le queryBound cut :=
    le_trans
      (le_trans (le_add_left threshold queryBound) (.inl (lt_succ_self _))) large
  have good : Family h r seedP seedS cut fresh :=
    ⟨p,s,u,v,source,keep,left,right,table⟩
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

/-- Choose one such response while retaining the old prefix, the
fixed seed, and extendibility for later query enlargements. -/
theorem Responds.safeContinuation
    (response : Responds h r seedP seedS k t i body env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (pointLimit requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh ∧
      NoNegativeBelow h pointLimit s key := by
  obtain ⟨bound,ready⟩ := response.auxiliaryBound wf admitted rank within root pointLimit
  obtain ⟨cut,fresh,p,s,u,v,after,above,source,keep,left,right,table,matching,continued⟩ :=
    continueAt stable (add requested bound)
  have large : le bound cut := le_trans (le_add_left requested bound) after
  exact ⟨cut,fresh,p,s,u,v,le_trans (le_add_right requested bound) after,above,
    source,keep,left,right,table,matching,continued,
    ready cut fresh p s u v large source keep left right table matching⟩

/-- The fixed bottom window of the already-built plan covers every
source in WindowPatch's protected family. This consumes actual source
data and the proved plan monotonicity, without a support-code bound. -/
theorem NoNegativeBelow.noWindowSource
    (safe : NoNegativeBelow h limit s key)
    {seed n start plan top : M}
    (built : Windows.Plan (Windows.Cover seed) n start plan)
    (inside : le top n) (bottom : Lookup plan (num 0) limit)
    (root : Key.Graph (num 0) env (atom 4 i body) key)
    (rank : Degree (atom 4 i body) q) :
    ¬ Windows.Source h s plan top key := by
  intro source
  obtain ⟨other,otherEnv,window,negative,_,typed,_,smaller,read,small,graph⟩ :=
    Windows.universalSource source root rank
  have within : le q n := le_trans (.inl smaller) inside
  have bounded := built.belowFirst within read bottom
  exact safe i other otherEnv (lt_of_lt_of_le small bounded) typed graph negative

#print axioms Responds.uniform
#print axioms Responds.auxiliaryBound
#print axioms Responds.safeContinuation
#print axioms NoNegativeBelow.noWindowSource
end LTF.RULES.RankTail.ResponsePrefixes
