import LTF.RULES.RankTailResponsePrefixes

/-! A real conditional source excludes every fixed negative source
with its consequent's universal key. The old antecedent bit is kept
while the response grows to include the actual selector updates.
No negative source is inferred from a false bit. -/
namespace LTF.RULES.RankTail.ResponsePrefixes
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF Absent)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k t : M}

theorem conditionalExcludesNegative
    {i sourceBody sourceEnv parentKey j antecedent body env chosen
      n negativeBody negativeEnv : M}
    (stable : ExtendibleTables.Extendible (Family h r seedP seedS) k t)
    (positive : mark seedP (atom 4 i sourceBody) sourceEnv)
    (rank : Degree (atom 4 i sourceBody) r)
    (sourceAdmitted : Assignment.Admissible (names h) sourceEnv)
    (sourceGraph : Key.Graph (num 0) sourceEnv (atom 4 i sourceBody) parentKey)
    (wa : WF antecedent) (wb : WF body) (absent : Absent j antecedent)
    (admitted : Assignment.Admissible (names h) env)
    (alias : Key.Graph (num 0) env (atom 4 j (atom 3 antecedent body)) parentKey)
    (target : Key.Graph (num 0) env (atom 4 j body) chosen)
    (negativeAdmitted : Assignment.Admissible (names h) negativeEnv)
    (negativeGraph : Key.Graph (num 0) negativeEnv (atom 4 n negativeBody) chosen)
    (smallCondition : lt (pair antecedent env) k)
    (condition : mark t antecedent env) :
    ¬ mark seedS (atom 4 n negativeBody) negativeEnv := by
  intro negative
  let record := pair (atom 4 j (atom 3 antecedent body))
    (pair (atom 3 antecedent (atom 4 j body)) env)
  let cut := S (add (add seedP seedS) record)
  have sourceSmall : lt (pair (atom 4 i sourceBody) sourceEnv) cut :=
    lt_of_lt_of_le (Names.bit_lt positive)
      (le_trans (le_add_right seedP seedS)
        (le_trans (le_add_right (add seedP seedS) record)
          (.inl (lt_succ_self _))))
  have negativeSmall : lt (pair (atom 4 n negativeBody) negativeEnv) cut :=
    lt_of_lt_of_le (Names.bit_lt negative)
      (le_trans (le_add_left seedP seedS)
        (le_trans (le_add_right (add seedP seedS) record)
          (.inl (lt_succ_self _))))
  have rowSmall : lt record cut :=
    lt_of_le_of_lt (le_add_left (add seedP seedS) record) (lt_succ_self _)
  obtain ⟨bound,room,box⟩ := FiniteResponses.responseBox cut
  let budget := prefixWitnessLimit (pair cut cut)
  obtain ⟨later,fresh,p,s,u,v,after,_,source,keep,left,right,table,matching,_⟩ :=
    continueAt stable (add bound budget)
  have within : le bound later := le_trans (le_add_right bound budget) after
  have large : le budget later := le_trans (le_add_left bound budget) after
  have denied := FiniteMarked.excludesCondition
    (Windows.Box.grow box within) (le_trans room within) large source
    (keep.1 _ _ positive) rank sourceAdmitted sourceSmall sourceGraph
    left right table wa wb absent admitted rowSmall alias
    (keep.2 _ _ negative) negativeAdmitted negativeSmall target negativeGraph
  exact denied ((matching (pair antecedent env) smallCondition).mp condition)

#print axioms conditionalExcludesNegative
end LTF.RULES.RankTail.ResponsePrefixes
