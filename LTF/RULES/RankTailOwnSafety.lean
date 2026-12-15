import LTF.RULES.RankTailOwnResponses
import LTF.RULES.RankTailBatchPatch

/-! One actual own-row budget excludes every negative alias in a
fixed source window. The same budget works for all batch keys. -/
namespace LTF.RULES.RankTail.OwnResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
open KeyDegree (Degree)
variable {M : Type} [Ops M] [IsPA M]
variable {h r : M}

theorem ownNegativeBound (pointLimit : M) :
    ∃ bound, ∀ actual p s u v table q key,
      le bound actual → Mask h actual p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v actual table →
      Coded.UniversalAt q key → le q r →
      OwnReady h bound key table →
      ResponsePrefixes.NoNegativeBelow h pointLimit s key := by
  let valueLimit := prefixWitnessLimit pointLimit
  obtain ⟨updates,updateBound⟩ := nextBoxBound pointLimit pointLimit valueLimit
  let buffer := add pointLimit updates
  let query := pair pointLimit updates
  let bound := add (S buffer) (S query)
  have individual : le buffer bound :=
    le_trans (le_of_lt (lt_succ_self buffer)) (le_add_right (S buffer) (S query))
  have limitRoom : le pointLimit bound :=
    le_trans (le_add_right pointLimit updates) individual
  have updateRoom : le updates bound :=
    le_trans (le_add_left pointLimit updates) individual
  have queryRoom : le query bound :=
    le_trans (le_of_lt (lt_succ_self query)) (le_add_left (S buffer) (S query))
  refine ⟨bound,?_⟩
  intro actual p s u v table q key large source left right joint atRank within own
  intro j other otherEnv small otherTyped origin negative
  have otherWF : WF other := NormImages.wfAll (source.formed (.inr negative))
  obtain ⟨root,rootEnv,formed,rootGraph,rootRank⟩ := atRank.2
  obtain ⟨degree,otherRank⟩ := KeyDegree.total (atom 4 j other)
  have sameDegree := Key.measureCoincide formed rootGraph origin rootRank otherRank
  have rank : Degree (atom 4 j other) q := sameDegree.symm ▸ otherRank
  obtain ⟨value,domain,selected,updated,next,forced⟩ :=
    ((source (atom 4 j other) otherEnv (.inr negative)).2.2.2
      j other q rfl rank).2 negative
  have parts := sourcePointParts small
  have valueSmall : lt value valueLimit :=
    lt_of_lt_of_le (selectorSmall selected)
      (witnessLimitBelow (.inl parts.2.2) (.inl parts.2.1))
  have updatedSmall : lt updated updates :=
    updateBound otherEnv j value updated parts.2.2 parts.1 valueSmall next
  have bodyQuery : lt (pair other updated) actual :=
    lt_of_lt_of_le (pair_lt_pair parts.2.1 updatedSmall)
      (le_trans queryRoom large)
  have headSmall : lt (atom 4 j other) bound :=
    lt_of_lt_of_le (lt_trans (fst_lt_pair (atom 4 j other) otherEnv) small) limitRoom
  have bodySmall : lt other bound := lt_of_lt_of_le parts.2.1 limitRoom
  have envSmall : lt updated bound := lt_of_lt_of_le updatedSmall updateRoom
  have updatedTyped := Assignment.preserves otherTyped domain next.1
  obtain ⟨otherKey,updatedGraph⟩ := Key.total updated (atom 4 j other) (num 0)
  have sameKey := Key.absentChange (RawTree.wfAllIntro j otherWF)
    (RawTree.absentAllBound j other) next.1 origin updatedGraph
  have atChosen : Key.Graph (num 0) updated (atom 4 j other) key :=
    sameKey.symm ▸ updatedGraph
  have yes : mark table other updated :=
    own (atom 4 j other) other updated headSmall bodySmall envSmall
      (.inr (.inr ⟨j,other,rfl,rfl,otherWF⟩)) updatedTyped atChosen
  exact (joint.forces updatedTyped bodyQuery
    (FiniteMarked.TailForces.onHigher forced within left right)).mp yes

/-- Every key uses the same budget and the same negative slice. -/
theorem batchNegativeBound (pointLimit : M) :
    ∃ bound, ∀ actual p s u v table q batch,
      le bound actual → Mask h actual p s →
      RankSlice.Slice p r u → RankSlice.Slice s r v →
      GlobalFiniteTable h u v actual table →
      BatchPatch.AtRank q batch → le q r →
      (∀ key, bit batch key → OwnReady h bound key table) →
      ∀ key, bit batch key → ResponsePrefixes.NoNegativeBelow h pointLimit s key := by
  obtain ⟨bound,ready⟩ := ownNegativeBound (h := h) (r := r) pointLimit
  refine ⟨bound,?_⟩
  intro actual p s u v table q batch large source left right joint ranked within own key added
  exact ready actual p s u v table q key large source left right joint
    (ranked key added) within (own key added)

#print axioms ownNegativeBound
#print axioms batchNegativeBound
end LTF.RULES.RankTail.OwnResponses
