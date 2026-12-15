import LTF.RULES.RankTailMinimumRaw
import LTF.RULES.RankTailRelativeSafe
import LTF.RULES.RankTailWindowCut

/-! A least responding false key has one actual safe response
which retains the entire old catalogue. Every raw tail in that
catalogue is true in this very response, and no actual negative
source with the same key occurs in the catalogue window. No changed
table or preservation of a changed profile is asserted. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Tower (names)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h ceiling seedP seedS bottom old : M}

/-- All witnesses refer to one F member and its actual Mask. -/
theorem Minimum.safeWindow
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (selected : Minimum F h bottom bottom old)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h ceiling seedP seedS cut table)
    (within : le selected.degree ceiling) (requested : M) :
    ∃ cut fresh p s u v, le requested cut ∧ le bottom cut ∧ F cut fresh ∧
      Mask h cut p s ∧ Free.Includes seedP seedS p s ∧
      RankSlice.Slice p ceiling u ∧ RankSlice.Slice s ceiling v ∧
      GlobalFiniteTable h u v cut fresh ∧
      AtomicResponses.AtomicTable h cut fresh ∧
      ExtendibleTables.Prefix bottom old fresh ∧
      ExtendibleTables.Extendible F cut fresh ∧
      ResponsePrefixes.NoNegativeBelow h bottom s selected.key ∧
      ∀ head tail env, FiniteCut.AtWindow bottom head tail env →
        Assignment.Admissible (names h) env →
        Key.Graph (num 0) env head selected.key → mark fresh tail env := by
  obtain ⟨cut,fresh,p,s,u,v,after,above,good,mask,keep,left,right,
      table,atoms,history,stable,safe,_⟩ :=
    Responds.directSafeContinuation defined closed actual selected.response
      selected.stable selected.formed selected.typed selected.rank within
      selected.graph bottom requested selected.small
  have matching : ExtendibleTables.Prefix bottom old fresh :=
    selected.matching.trans (history.restrict selected.above)
  refine ⟨cut,fresh,p,s,u,v,after,le_trans selected.above above,good,
    mask,keep,left,right,table,atoms,matching,stable,safe,?_⟩
  intro head tail env row typed graph
  exact (matching (pair tail env) (WindowClosure.tailPoint row)).mp
    (selected.rawTail actual row typed graph)

#print axioms Minimum.safeWindow
end LTF.RULES.RankTail.RelativeResponses
