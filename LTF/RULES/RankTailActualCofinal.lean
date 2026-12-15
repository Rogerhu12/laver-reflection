import LTF.RULES.RankTailActualMinimum
import LTF.RULES.RankTailOwnSafety

/-! Full own-response witnesses from a minimum in an arbitrary real
input family. The same input table retains all original family
conditions; the final map to the atomic family is only forward. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h r seedP seedS nodes anchor initial : M}

/-- Safety is proved for every actual representation of the selected
input table. The uniform own budget is fixed before choosing it. -/
theorem Minimum.answerWithSafety
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h nodes anchor initial)
    (room : le nodes anchor) (within : le selected.degree r) (requested : M) :
    ∃ cut table, le requested cut ∧ le selected.historyCut cut ∧
      le (pair requested requested) cut ∧ F cut table ∧
      ExtendibleTables.Prefix selected.historyCut selected.history table ∧
      ExtendibleTables.Extendible F cut table ∧
      OwnResponses.OwnReady h requested selected.key table ∧
      ∀ actualCut p s u v, le cut actualCut → Mask h actualCut p s →
        RankSlice.Slice p r u → RankSlice.Slice s r v →
        GlobalFiniteTable h u v actualCut table →
        ResponsePrefixes.NoNegativeBelow h requested s selected.key := by
  obtain ⟨bound,safe⟩ := OwnResponses.ownNegativeBound (h := h) (r := r) requested
  let tail := add bound (pair requested requested)
  let demand := add requested tail
  have requestDemand : le requested demand := le_add_right requested tail
  have restDemand : le tail demand := le_add_left requested tail
  have boundDemand : le bound demand :=
    le_trans (le_add_right bound (pair requested requested)) restDemand
  have boxDemand : le (pair requested requested) demand :=
    le_trans (le_add_left bound (pair requested requested)) restDemand
  obtain ⟨cut,table,large,above,good,history,continued,own⟩ :=
    Minimum.answer defined closed actual selected room demand
  have universal : Coded.UniversalAt selected.degree selected.key :=
    ⟨Truncate.universalKey selected.graph,
      atom 4 selected.binder selected.body,selected.env,
      RawTree.wfAllIntro selected.binder selected.formed,selected.graph,selected.rank⟩
  refine ⟨cut,table,le_trans requestDemand large,above,
    le_trans boxDemand large,good,history,continued,
    OwnResponses.OwnReady.lower own requestDemand,?_⟩
  intro actualCut p s u v actualRoom source left right joint
  exact safe actualCut p s u v table selected.degree selected.key
    (le_trans (le_trans boundDemand large) actualRoom)
    source left right joint universal within
    (OwnResponses.OwnReady.lower own boundDemand)

/-- This is the literal own-cofinal interface for the original seed.
Its Mask, both exact slices, global table and atomic readings use the
very cutoff whose full prefix is genuinely extendible. -/
theorem Minimum.cofinal
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (actual : ∀ cut table, F cut table →
      AtomicResponses.Family h r seedP seedS cut table)
    (selected : Minimum F h nodes anchor initial)
    (room : le nodes anchor) (within : le selected.degree r) :
    OwnResponses.Cofinal h r seedP seedS
      selected.historyCut selected.history selected.key := by
  intro requested
  obtain ⟨cut,table,after,above,box,good,history,continued,own,safe⟩ :=
    Minimum.answerWithSafety defined closed actual selected room within requested
  obtain ⟨⟨p,s,u,v,source,keep,left,right,joint⟩,atoms⟩ := actual cut table good
  exact ⟨cut,table,p,s,u,v,after,above,box,source,keep,left,right,joint,
    atoms,history,own,safe cut p s u v (le_refl cut) source left right joint,
    continued.map actual⟩

#print axioms Minimum.answerWithSafety
#print axioms Minimum.cofinal
end LTF.RULES.RankTail.RelativeResponses
