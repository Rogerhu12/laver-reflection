import LTF.DESCENT.TrialSource
import LTF.TOP2.LanguagePowerPaid
import LTF.TOP2.LanguageGatherPaid
import LTF.TOP2.BranchMergeCollect

/-! One finite list, charged on the same chain and at the same
observation point as all internally indexed scheme instances. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.B.HeadCheck
open LTF.TOP2.Branch
open LTF.TOP3.Command.Heredity.Expiry
open LTF.LA2.Checker (WF)
variable {M X : Type} [Ops M] [IsPA M]

open LTF.TOP3.Command (Closes)
open LTF.B.ZFHelpers (span)

private theorem five {i : Nat} {p : B.Fm} {d : M}
    (lo : lt (num (B.Fm.all i p).code) d) : le (num 5) d := by
  rw [B.Fm.code,B.node,numCons] at lo
  rw [numeral 4]
  exact succ_le_of_lt (lt_trans (fst_lt_pair ..) lo)

theorem payRows : Added.Paid extras 19 := by
  intro M _ _ s t h b k v d H X l T P raw rank g p c hi tbl logic _ budget a ha lo
  rcases List.mem_cons.mp ha with rfl|h
  · have mark := five lo
    have two := le_trans (le_of_lt (num_lt.mpr (by decide : 2 < 5))) mark
    intro w y path miss
    exact Closes.weaken (Shelter.fullCover tbl logic two lo)
      (le_trans (le_of_lt (num_lt.mpr (by decide : 11 < 19))) budget) path miss
  have e : a = Boxes.formula := List.mem_singleton.mp h
  subst a
  have mark := five lo
  intro w y path miss
  exact Closes.weaken (Boxes.fullBox tbl logic mark lo) budget path miss

def support : List B.Fm :=
  extras ++ ([Merge.powerTest] ++ [Collects.formula (Merge.pull Merge.crop)])

def supportCost : Nat := max 19 (max 20 (13 + span (Collects.body (Merge.pull Merge.crop))))

theorem paySupport : Added.Paid support supportCost :=
  Added.combine payRows (Added.combine Power.paid (Gather.paid (Merge.pull Merge.crop)))

theorem supported (ρ : Fin 8 → M) (bad : SatCtx (base ρ) I.Schedule.bad) :
    ∃ V : M → Prop, Definable V ∧ Truth V ∧ Atomic V ∧
      (∀ q z, Source q z → ∀ e, V (pair q e)) ∧ (∀ x y, R V x y → ¬ R V y x) ∧
      ∀ f ∈ support, ∀ e, V (pair (num f.code) e) :=
  modelWith paySupport ρ bad

#print axioms supported
end LTF.DESCENT.Trial
