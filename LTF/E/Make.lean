import LTF.I.Dispatch
import LTF.E.Selected
import LTF.E.Time

/-! Restriction of the synchronizing row to the initial segment ending
at the left cell. Use `restriction` for the query in the selected line.
`make` needs only the trial projection. It constructs the same descriptor
even when the trial is too short for a query.

In the standard interpretation, `trialInput` supplies the hypotheses of
`Input.scope`, `Input.guard`, `Input.read` and `Input.full`. For a query at
time k the two valid cells satisfy the lower and upper marker tests,
165 ≤ k and k + 158 ≤ len. The guard is equality after transport by P at
k + 1. Membership at k + 147 uses the product of a visit row with P.
The time certificate implies both qualification bits and eligibility.
`standard` gives the comparison in this interpretation. The PA derivation
of the comparison still needs the three sequents listed in `qualify`. -/
namespace LTF.E.Coded
open Laver.Arith
open LTF.I

set_option maxRecDepth 4096

theorem context_eq (r : Lines.Reading) :
    r.selected = selection (Instruction.schemeAt (.var 1) (.var 0))
      Lines.active (Lines.table r.truth).prior r.plan.schedule.values
      datum.accepted.lift.lift.lift r.plan.schedule.diagram.enough
      (.neg datum.hit) r.plan.schedule.diagram.tests := rfl

theorem make (r : Lines.Reading) : restriction.Make r.selected := by
  rw [context_eq]
  exact makeSelected _ _ _ _ _ _ _ _

theorem standard (r : Lines.Reading) (ρ : Env 8) (h : Holds ρ r.selected) :
    restriction.law.eval ρ := by
  rw [context_eq] at h
  exact selectedLaw _ _ _ _ _ _ _ _ ρ h

/-- Remaining PA obligations to apply comparison at this line. -/
theorem qualify (r : Lines.Reading)
    (domain : restriction.Domain r.selected) (forward : restriction.Forward r.selected)
    (reverse : restriction.Reverse r.selected) :
    Proof r.selected restriction.law :=
  restriction.qualify (make r) (time _) domain (decision _) forward reverse

#check make
#check qualify
#check standard
#check trialLaw
#check record_exact
#check Input.guard
#check Input.read
#check Input.full
#print axioms make
#print axioms qualify
#print axioms standard
#print axioms trialLaw
#print axioms Input.full
end LTF.E.Coded
