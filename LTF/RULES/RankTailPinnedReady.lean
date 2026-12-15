import LTF.RULES.RankTailReadyPriority
import LTF.RULES.RankTailPinnedCofinal

/-! Align the relative minimum with the prepared priority. A smaller
relative responder would provide an actual smaller prepared priority
for the original seed, by forgetting the literal seed enlargement.
The original chosen key and certificate coefficients are preserved. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {h r originalP originalS seedP seedS k old rows goalCut columns
  keyCut limit graph positive negative : M}
variable (ready : ReadyPriority.Minimum h r originalP originalS k old)

local notation "ReadyFamily" =>
  Family h r seedP seedS k old ready.conditionCut ready.condition rows goalCut
    columns ready.degree ready.key keyCut limit graph positive negative

local notation "ReadyMinimum" =>
  Minimum h r seedP seedS k old ready.conditionCut ready.condition rows goalCut
    columns ready.degree ready.key keyCut limit graph positive negative

theorem readyNoLower
    (included : Free.Includes originalP originalS seedP seedS)
    {other : M}
    (possible : RelativeResponses.Possible ReadyFamily h k
      ready.conditionCut ready.condition other) :
    ¬ lt other ready.degree := by
  intro lower
  obtain ⟨selected⟩ := RelativeResponses.select
    (familyDefined h r seedP seedS k old ready.conditionCut ready.condition
      rows goalCut columns ready.degree ready.key keyCut limit graph positive negative)
    possible
  have smaller : le selected.degree other :=
    le_of_not_lt (selected.least other possible)
  have below : lt selected.degree ready.degree := lt_of_le_of_lt smaller lower
  have within : le selected.degree r :=
    .inl (lt_of_lt_of_le below ready.within)

  have responses := Minimum.cofinal selected ready.above within included
  have denied : ¬ mark old (atom 4 selected.binder selected.body) selected.env := by
    intro yes
    exact selected.denied ((ready.matching _ selected.small).mp yes)
  have history : ExtendibleTables.Prefix k old selected.history :=
    ready.matching.trans (selected.matching.restrict ready.above)
  have earlier : ReadyPriority.Possible h r originalP originalS k old selected.degree :=
    ⟨selected.binder,selected.body,selected.env,selected.key,
      selected.historyCut,selected.history,selected.small,selected.formed,
      selected.typed,selected.rank,within,selected.graph,denied,
      le_trans ready.above selected.above,history,responses⟩
  exact ready.least selected.degree earlier below

/-- The returned minimum is rooted at the original prepared point.
Its degree and key are definitionally the unchanged prepared values. -/
def minimumAtReady
    (included : Free.Includes originalP originalS seedP seedS)
    (stable : ExtendibleTables.Extendible ReadyFamily
      ready.conditionCut ready.condition) :
    ReadyMinimum := {
  binder := ready.binder
  body := ready.body
  env := ready.env
  degree := ready.degree
  key := ready.key
  historyCut := ready.conditionCut
  history := ready.condition
  small := ready.small
  formed := ready.formed
  typed := ready.typed
  rank := ready.rank
  graph := ready.graph
  denied := ready.conditionDenied
  above := le_refl ready.conditionCut
  matching := ExtendibleTables.Prefix.refl ready.conditionCut ready.condition
  stable := stable
  response := selectedResponds ready.formed ready.typed ready.graph
  least := fun other possible lower => readyNoLower ready included possible lower
}

#print axioms readyNoLower
#print axioms minimumAtReady
end LTF.RULES.RankTail.FiniteRefutation.Pinned
