import LTF.RULES.RankTailConditionalResponses
import LTF.RULES.ExtendibleTables

/-! Persistent finite prefixes of actual lower-rank responses.
The support seed stays fixed; the responding Mask may grow when the
cut grows. Every continuation still contains that seed and uses the
exact lower slices of its own actual response. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k l t : M}

def Family (h r seedP seedS cut t : M) :=
  ∃ p s u v,
    Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
    RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
    GlobalFiniteTable h u v cut t

theorem familyDefined (h r seedP seedS : M) :
    Definable₂ (Family h r seedP seedS) := by
  unfold Definable₂ Family Free.Includes
  repeat' first
    | apply maskDef h
    | apply sliceDef
    | apply app₄ (tableDefined h)
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex

theorem Family.restrict (good : Family h r seedP seedS l t) (small : le k l) :
    Family h r seedP seedS k t := by
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good
  exact ⟨p,s,u,v,weakenBound source small,keep,left,right,table.restrict small⟩

theorem familyClosed (h r seedP seedS : M) :
    ExtendibleTables.Closed (Family h r seedP seedS) :=
  fun smaller good => good.restrict smaller

/-- Genuine nonemptiness: the fixed seed supplies a stronger Mask;
the lower IH is applied only to that response's exact r-slices. -/
theorem inhabited (seed : Live h seedP seedS) (joint : Joint h r) (cut : M) :
    ∃ t, Family h r seedP seedS cut t := by
  obtain ⟨threshold,ready⟩ := joint.eventually cut
  obtain ⟨p,s,source,keep⟩ := seed (add threshold cut)
  obtain ⟨u,left⟩ := RankSlice.clip p r
  obtain ⟨v,right⟩ := RankSlice.clip s r
  obtain ⟨t,table⟩ := ready u v
    (weakenBound (source.clip left right) (le_add_right threshold cut))
    (RankPersistent.closed left right)
  exact ⟨t,p,s,u,v,weakenBound source (le_add_left threshold cut),
    keep,left,right,table⟩

theorem complete (seed : Live h seedP seedS) (joint : Joint h r) (prefixCut : M) :
    ∃ t, Family h r seedP seedS prefixCut t ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) prefixCut t :=
  ExtendibleTables.complete (familyDefined h r seedP seedS)
    (familyClosed h r seedP seedS) (inhabited seed joint) prefixCut

theorem boundedPrefix (seed : Live h seedP seedS) (joint : Joint h r) (prefixCut : M) :
    ∃ t, lt t (pow (num 2) prefixCut) ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) prefixCut t :=
  ExtendibleTables.boundedPrefix (familyDefined h r seedP seedS)
    (familyClosed h r seedP seedS) (inhabited seed joint) prefixCut

/-- Later queries grow both the actual Mask challenge and table cut;
all original prefix bits and the fixed support seed are retained. -/
theorem continueAt
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le k cut ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p r u ∧ RankSlice.Slice s r v ∧
      GlobalFiniteTable h u v cut fresh ∧
      ExtendibleTables.Prefix k t fresh ∧
      ExtendibleTables.Extendible (Family h r seedP seedS) cut fresh := by
  let cut := add k requested
  obtain ⟨fresh,good,matching,continued⟩ :=
    stable.extend (familyDefined h r seedP seedS) (familyClosed h r seedP seedS) cut
  obtain ⟨p,s,u,v,source,keep,left,right,table⟩ := good
  exact ⟨cut,fresh,p,s,u,v,le_add_left k requested,le_add_right k requested,
    source,keep,left,right,table,matching,continued⟩

/-- An inst/self consequent in the old prefix is true there. The
source update may lie farther away; continueAt obtains it without
changing the queried old bit. -/
theorem directTail
    {i body sourceEnv chosen head tail env : M}
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedP (atom 4 i body) sourceEnv)
    (rank : Degree (atom 4 i body) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (root : Key.Graph (num 0) sourceEnv (atom 4 i body) chosen)
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) env)
    (otherGraph : Key.Graph (num 0) env head chosen)
    (small : lt (pair tail env) k) : mark t tail env := by
  let record := pair head (pair tail env)
  let cut := S (add seedP record)
  have sourceSmall : lt (pair (atom 4 i body) sourceEnv) cut :=
    lt_of_lt_of_le (Names.bit_lt marked)
      (le_trans (le_add_right seedP record) (.inl (lt_succ_self _)))
  have rowSmall : lt (pair head (pair tail env)) cut :=
    lt_of_le_of_lt (le_add_left seedP record) (lt_succ_self _)
  obtain ⟨bound,room,box⟩ := FiniteResponses.responseBox cut
  let budget := prefixWitnessLimit (pair cut cut)
  obtain ⟨later,fresh,p,s,u,v,after,_,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable (add bound budget)
  have within : le bound later := le_trans (le_add_right bound budget) after
  have large : le budget later := le_trans (le_add_left bound budget) after
  have yes := FiniteResponses.directTail
    (Windows.Box.grow box within) (le_trans room within) large source
    (keep.1 _ _ marked) rank sourceAdmitted sourceSmall root left right table
    law admitted rowSmall otherGraph
  exact (matching (pair tail env) small).mpr yes

/-- Preserve the old condition and old consequent while moving to
an actual response large enough for the later counterquery. The two
preserved bits are in the same prefix, not in two independently
chosen tables. -/
theorem conditionalTail
    {i sourceBody sourceEnv parentKey antecedent body conditionEnv chosen head tail env : M}
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedP (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF antecedent) (wb : WF body) (absent : Absent i antecedent)
    (conditionAdmitted : Assignment.Admissible (names h) conditionEnv)
    (parentGraph : Key.Graph (num 0) conditionEnv
      (atom 4 i (atom 3 antecedent body)) parentKey)
    (targetGraph : Key.Graph (num 0) conditionEnv (atom 4 i body) chosen)
    (law : FiniteResponses.Direct head tail)
    (admitted : Assignment.Admissible (names h) env)
    (otherGraph : Key.Graph (num 0) env head chosen)
    (smallCondition : lt (pair antecedent conditionEnv) k)
    (smallTail : lt (pair tail env) k)
    (condition : mark t antecedent conditionEnv) : mark t tail env := by
  let major := pair (atom 4 i (atom 3 antecedent body))
    (pair (atom 3 antecedent (atom 4 i body)) conditionEnv)
  let goal := pair head (pair tail env)
  let cut := S (add seedP (add major goal))
  have sourceSmall : lt (pair (atom 4 i sourceBody) sourceEnv) cut :=
    lt_of_lt_of_le (Names.bit_lt marked)
      (le_trans (le_add_right seedP (add major goal)) (.inl (lt_succ_self _)))
  have majorSmall : lt major cut :=
    lt_of_le_of_lt
      (le_trans (le_add_right major goal) (le_add_left seedP (add major goal)))
      (lt_succ_self _)
  have goalSmall : lt goal cut :=
    lt_of_le_of_lt
      (le_trans (le_add_left major goal) (le_add_left seedP (add major goal)))
      (lt_succ_self _)
  obtain ⟨bound,room,box⟩ := FiniteResponses.responseBox cut
  let budget := prefixWitnessLimit (pair cut cut)
  obtain ⟨later,fresh,p,s,u,v,after,_,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable (add bound budget)
  have within : le bound later := le_trans (le_add_right bound budget) after
  have large : le budget later := le_trans (le_add_left bound budget) after
  have retained := (matching (pair antecedent conditionEnv) smallCondition).mp condition
  have yes := ConditionalResponses.directTail
    (Windows.Box.grow box within) (le_trans room within) large source
    (keep.1 _ _ marked) rank sourceAdmitted sourceSmall sourceGraph
    wa wb absent conditionAdmitted majorSmall parentGraph targetGraph left right table
    law admitted goalSmall otherGraph retained
  exact (matching (pair tail env) smallTail).mpr yes

#print axioms familyDefined
#print axioms inhabited
#print axioms complete
#print axioms continueAt
#print axioms directTail
#print axioms conditionalTail
end LTF.RULES.RankTail.ResponsePrefixes
