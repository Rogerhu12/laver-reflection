import LTF.RULES.RankTailCofinalBatch
import LTF.RULES.RankTailPinnedFamily
import LTF.RULES.RankTailBatchPatch

/-! Same-degree coexisting batches can cover an arbitrary fixed key
bound. Their eligible keys need not be visible in the original priority
window. The original chosen key remains a member of the same batch. -/
namespace LTF.RULES.RankTail.OwnBatches
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h q bound chosen key : M}

theorem rankScopeDefined (q : M) : Definable (Coded.UniversalAt q) := by
  unfold Definable
  exact app₂ Coded.universalAtDefined (dt_const q) (dt_var 0)

theorem chooseRanked
    (defined : Definable₂ F)
    (inside : lt chosen bound)
    (universal : Coded.UniversalAt q chosen)
    (every : ∀ cut, ∃ table, F cut table ∧ OwnResponses.OwnReady h cut chosen table) :
    Nonempty (Saturated h F (Coded.UniversalAt q) bound chosen) :=
  choose defined (rankScopeDefined q) (singleton inside universal every)

theorem Saturated.ranked
    (state : Saturated h F (Coded.UniversalAt q) bound chosen) :
    BatchPatch.AtRank q state.code := state.member.2.2.1

/-- This absorption has no visibility or old-falsity hypothesis.
The new key must coexist on the same original table as every old key. -/
theorem Saturated.absorbRanked
    (state : Saturated h F (Coded.UniversalAt q) bound chosen)
    (inside : lt key bound)
    (universal : Coded.UniversalAt q key)
    (together : ∀ cut, ∃ table, Family h F state.code cut table ∧
      OwnResponses.OwnReady h cut key table) : bit state.code key :=
  state.memberOfCofinal inside universal together

#print axioms chooseRanked
#print axioms Saturated.absorbRanked
end LTF.RULES.RankTail.OwnBatches

namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d bound : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

/-- Widening this batch bound leaves every coefficient of the
original pinned certificate and its original observation window fixed. -/
theorem chooseWideCofinalBatch
    (every : ∀ requested, ∃ table, FamilyHere requested table)
    (inside : lt chosen bound)
    (universal : Coded.UniversalAt q chosen) :
    Nonempty (OwnBatches.Saturated h FamilyHere
      (Coded.UniversalAt q) bound chosen) :=
  OwnBatches.chooseRanked
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    inside universal
    (by
      intro cut
      obtain ⟨table,good⟩ := every cut
      exact ⟨table,good,good.own⟩)

#print axioms chooseWideCofinalBatch
end LTF.RULES.RankTail.FiniteRefutation.Pinned
