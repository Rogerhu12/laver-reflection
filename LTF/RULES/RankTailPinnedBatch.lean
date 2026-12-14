import LTF.RULES.RankTailResponseBatch
import LTF.RULES.RankTailPinnedMinimum

/-! A single pinned continuation realizes all own consequents and
all bounded negative exclusions for the complete least-degree
response batch. No new family or certificate is selected. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
open ResponsePrefixes (NoNegativeBelow)
open RelativeResponses.Pattern (Saturated Batch)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph positive negative historyCut current pointLimit batch key : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

local notation "StateHere" => Saturated FamilyHere h k l base

local notation "MinimumHere" =>
  Minimum h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative

/-- One actual representation is used throughout the predicate. Its
cutoff may exceed the requested cutoff of the pinned family. -/
def BatchSafeAt
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph positive negative historyCut current pointLimit batch key cut : M) :=
  bit batch key → ∀ fresh actual p s u v, le cut actual →
    Family h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative cut fresh →
    Mask h actual p s →
    RankSlice.Slice p r u → RankSlice.Slice s r v →
    GlobalFiniteTable h u v actual fresh →
    ExtendibleTables.Prefix historyCut current fresh →
    NoNegativeBelow h pointLimit s key

theorem batchSafeDefined
    (h r seedP seedS k old l base rows goalCut columns q chosen keyCut
      limit graph positive negative historyCut current pointLimit batch : M) :
    Definable₂ (BatchSafeAt h r seedP seedS k old l base rows goalCut columns
      q chosen keyCut limit graph positive negative historyCut current pointLimit batch) := by
  unfold Definable₂ BatchSafeAt NoNegativeBelow atom le
  repeat' first
    | apply app₂ (familyDefined h r seedP seedS k old l base rows goalCut columns
        q chosen keyCut limit graph positive negative)
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply app₂ (ExtendibleTables.prefixDefined historyCut)
    | apply SelfInner.admittedDef
    | apply app₄ Key.defGraph
    | apply dp_mark
    | apply dp_bit
    | apply dt_pair
    | apply dt_var
    | apply dt_const
    | apply dp_lt
    | apply dp_eq
    | apply dp_not
    | apply dp_or
    | apply dp_and
    | apply dp_imp
    | apply dp_all

theorem batchSafeBound (state : StateHere)
    (records : Batch state.code base q batch)
    (within : le q r) (pointLimit : M) :
    ∃ bound, ∀ cut, le bound cut → ∀ key,
      BatchSafeAt h r seedP seedS k old l base rows goalCut columns q chosen
        keyCut limit graph positive negative state.cut state.table pointLimit batch key cut := by
  let Ready := BatchSafeAt h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph positive negative state.cut state.table pointLimit batch
  have every (key : M) : Cutoff.Large (Ready key) := by
    by_cases added : bit batch key
    · obtain ⟨i,body,env,_,wf,typed,rank,_,origin,response⟩ :=
        Batch.responses state records added
      obtain ⟨bound,ready⟩ :=
        Responds.auxiliaryBound response wf typed rank within origin pointLimit
      refine ⟨bound,?_⟩
      intro cut later _ fresh actual p s u v room good source left right table matching
      exact ready cut fresh actual p s u v (le_of_lt later) room
        good source left right table matching
    · exact ⟨num 0,fun _ _ yes => (added yes).elim⟩
  obtain ⟨threshold,allKeys⟩ := Cutoff.collect batch Ready
    (batchSafeDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph positive negative state.cut state.table pointLimit batch) every
  refine ⟨S threshold,?_⟩
  intro cut later key added
  exact allKeys cut (lt_of_lt_of_le (lt_succ_self threshold) later)
    key (Names.bit_lt added) added

/-- Every member of the complete batch is itself a minimum at the
unchanged prepared degree. Its actual responding history is the same
selected history for all members. -/
theorem batchClause (minimum : MinimumHere) (same : minimum.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (added : bit batch key) {cut table head tail env : M}
    (above : le state.cut cut)
    (history : ExtendibleTables.Prefix state.cut state.table table)
    (stable : ExtendibleTables.Extendible FamilyHere cut table)
    (law : FiniteCut.Clause head tail)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) cut)
    (aliasGraph : Key.Graph (num 0) env head key) :
    mark table tail env := by
  obtain ⟨i,body,sourceEnv,sourceSmall,wf,sourceTyped,rank,denied,origin,response⟩ :=
    Batch.responses state records added
  let another : MinimumHere := {
    binder := i
    body := body
    env := sourceEnv
    degree := q
    key := key
    historyCut := state.cut
    history := state.table
    small := sourceSmall
    formed := wf
    typed := sourceTyped
    rank := rank
    graph := origin
    denied := denied
    above := state.above
    matching := state.history
    stable := state.stable
    response := response
    least := fun other possible lower =>
      minimum.least other possible (same.symm ▸ lower)
  }
  exact Minimum.clause another room above history stable law typed small aliasGraph

/-- This is one actual family member with one table. The common
negative-safety budget is chosen before selecting that member and
applies to every actual representation of the selected table. -/
theorem batchAnswer (minimum : MinimumHere) (same : minimum.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (within : le q r) (requested : M) :
    ∃ cut table, le requested cut ∧ le state.cut cut ∧
      FamilyHere cut table ∧
      ExtendibleTables.Prefix state.cut state.table table ∧
      ExtendibleTables.Extendible FamilyHere cut table ∧
      (∀ key, bit batch key → OwnResponses.OwnReady h requested key table) ∧
      ∀ actual p s u v, le cut actual → Mask h actual p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        GlobalFiniteTable h u v actual table →
        ∀ key, bit batch key → NoNegativeBelow h requested s key := by
  obtain ⟨bound,allKeys⟩ := batchSafeBound state records within requested
  let target := add requested (pair requested requested)
  obtain ⟨cut,table,after,above,good,history,continued⟩ :=
    continueAt state.stable (add target bound)
  have targetRoom : le target cut :=
    le_trans (le_add_right target bound) after
  have requestRoom : le requested cut :=
    le_trans (le_add_right requested (pair requested requested)) targetRoom
  have box : le (pair requested requested) cut :=
    le_trans (le_add_left requested (pair requested requested)) targetRoom
  have large : le bound cut := le_trans (le_add_left target bound) after
  refine ⟨cut,table,requestRoom,above,good,history,continued,?_,?_⟩
  · intro key added head tail env hh ht he law typed aliasGraph
    exact batchClause minimum same state records room added above history continued
      law typed (lt_of_lt_of_le (pair_lt_pair ht he) box) aliasGraph
  · intro actual p s u v actualRoom source left right joint key added
    exact allKeys cut large key added table actual p s u v actualRoom
      good source left right joint history

/-- Simultaneous raising preserves all own tails of all batch keys,
including nonmonotone Boolean subformulas. It uses their strict lower
hulls, not monotonicity of guards. -/
theorem batchPatchedClause {P : M → Prop} {source plan top : M}
    (predicate : Definable P)
    (minimum : MinimumHere) (same : minimum.degree = q)
    (state : StateHere) (records : Batch state.code base q batch)
    (room : le k l) (added : bit batch key) {cut table head tail env : M}
    (above : le state.cut cut)
    (history : ExtendibleTables.Prefix state.cut state.table table)
    (stable : ExtendibleTables.Extendible FamilyHere cut table)
    (matching : ∀ c e, WF c → Assignment.Admissible (names h) e →
      lt (pair c e) cut → (mark table c e ↔ Patch.Read P c e))
    (law : FiniteCut.Clause head tail)
    (typed : Assignment.Admissible (names h) env)
    (small : lt (pair tail env) cut)
    (aliasGraph : Key.Graph (num 0) env head key) :
    Patch.Read (BatchPatch.Terminal P h source plan top q batch) tail env := by
  have yes := batchClause minimum same state records room added above history stable
    law typed small aliasGraph
  obtain ⟨i,body,sourceEnv,_,wf,_,rank,_,origin,_⟩ :=
    Batch.responses state records added
  obtain ⟨degree,headDegree⟩ := KeyDegree.total head
  have equalRank := Key.measureCoincide (RawTree.wfAllIntro i wf)
    origin aliasGraph rank headDegree
  have actual : Degree head q := equalRank.symm ▸ headDegree
  have hull := law.lower actual
  exact (BatchPatch.lowerRead predicate (Batch.atRank state records) hull).mpr
    ((matching tail env (RankBoolean.formed hull) typed small).mp yes)

#print axioms batchSafeBound
#print axioms batchClause
#print axioms batchAnswer
#print axioms batchPatchedClause
end LTF.RULES.RankTail.FiniteRefutation.Pinned
