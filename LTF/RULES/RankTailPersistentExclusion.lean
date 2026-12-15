import LTF.RULES.RankTailResponseTruth

/-! A response stable under all sufficiently large continuations
cannot have a fixed negative source of the same universal key.
The finite selector is collected before the response Mask is chosen. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Choice (Next)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t i body env q : M}

theorem Responds.excludesNegative
    (response : Responds h r seedP seedS k t i body env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (marked : mark seedS (atom 4 i body) env)
    (rank : Degree (atom 4 i body) q) (within : le q r)
    (admitted : Assignment.Admissible (names h) env) : False := by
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
  obtain ⟨threshold,allResponses⟩ :=
    Cutoff.collect (witnessLimit env body) P defined every
  obtain ⟨updates,bounded⟩ := nextValueBound env i (witnessLimit env body)
  let queryBound := pair (S body) updates
  obtain ⟨later,fresh,p,s,u,v,after,_,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable (S (add threshold queryBound))
  have high : lt threshold later :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (le_add_right threshold queryBound) (lt_succ_self _)) after
  have room : le queryBound later :=
    le_trans
      (le_trans (le_add_left threshold queryBound) (.inl (lt_succ_self _))) after
  have actual : mark s (atom 4 i body) env := keep.2 _ _ marked
  obtain ⟨value,domain,selected,updated,next,forced⟩ :=
    ((source (atom 4 i body) env (.inr actual)).2.2.2
      i body q rfl rank).2 actual
  have smallValue := selectorSmall selected
  have smallUpdate := bounded value updated smallValue next
  have smallBody : lt (pair body updated) later :=
    lt_of_lt_of_le (pair_lt_pair (lt_succ_self body) smallUpdate) room
  have yes : mark fresh body updated :=
    allResponses later high value smallValue domain updated fresh next
      ⟨p,s,u,v,source,keep,left,right,table⟩ matching
  have no : ¬ mark fresh body updated := fun yes =>
    (table.forces (Assignment.preserves admitted domain next.1) smallBody
      (FiniteMarked.TailForces.onHigher forced within left right)).mp yes
  exact no yes

theorem Responds.excludesNegativeKey
    (response : Responds h r seedP seedS k t i body env)
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (wf : WF body) (admitted : Assignment.Admissible (names h) env)
    {j other otherEnv key : M}
    (otherWF : WF other)
    (otherTyped : Assignment.Admissible (names h) otherEnv)
    (first : Key.Graph (num 0) env (atom 4 i body) key)
    (second : Key.Graph (num 0) otherEnv (atom 4 j other) key)
    (marked : mark seedS (atom 4 j other) otherEnv)
    (rank : Degree (atom 4 j other) q) (within : le q r) : False := by
  have binders := Patch.sameBinder first second
  subst j
  exact Responds.excludesNegative
    (Responds.alias response wf otherWF admitted otherTyped first second)
    stable marked rank within otherTyped

#print axioms Responds.excludesNegative
#print axioms Responds.excludesNegativeKey
end LTF.RULES.RankTail.ResponsePrefixes
