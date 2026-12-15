import LTF.RULES.RankTailWideCofinalBatch
import LTF.RULES.RankTailRepairInitial

/-! The literal pinned refutation supplies a genuine repaired family.
Its finite common-table batch is selected once, independently of later
requested cutoffs. The original graph and priority data are retained. -/
namespace LTF.RULES.RankTail.FiniteRefutation.Pinned
open LTF.A.Model LTF.H6
variable {M : Type} [Ops M] [IsPA M]
variable {h r seedP seedS k old l base rows goalCut columns q chosen keyCut
  limit graph a d bound : M}

local notation "FamilyHere" =>
  Family h r seedP seedS k old l base rows goalCut columns q chosen
    keyCut limit graph a d

/-- The same chosen batch has actual extendible repaired tables at
every cutoff. Their original inputs retain every pinned field. -/
theorem repairFamily
    (every : ∀ requested, ∃ table, FamilyHere requested table)
    (room : le k l) (history : ExtendibleTables.Prefix k old base)
    (inside : lt chosen bound)
    (universal : Coded.UniversalAt q chosen)
    (visible : ResponsePrefixes.Visible h k chosen)
    (within : le q r) :
    ∃ state : OwnBatches.Saturated h FamilyHere
        (Coded.UniversalAt q) bound chosen,
      ∀ requested, ∃ output,
        Repair.Family FamilyHere h r seedP seedS state.code
          k columns q chosen old requested output ∧
        ExtendibleTables.Extendible
          (Repair.Family FamilyHere h r seedP seedS state.code
            k columns q chosen old) requested output := by
  obtain ⟨state⟩ := chooseWideCofinalBatch every inside universal
  refine ⟨state,?_⟩
  intro requested
  exact Repair.complete
    (familyDefined h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (familyClosed h r seedP seedS k old l base rows goalCut columns q chosen
      keyCut limit graph a d)
    (fun _ _ good => good.atomic)
    (fun _ _ good => history.trans (good.history.restrict room))
    state.member.2.2.2 state.ranked state.member.2.1 visible within requested

#print axioms repairFamily
end LTF.RULES.RankTail.FiniteRefutation.Pinned
