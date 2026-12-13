import LTF.E.ComparePA
import LTF.E.Make

/-! The three PA sequents for the selected line, followed by the law
for the original restriction query. No reading or successful visit is
assumed of the descriptor. -/
namespace LTF.E.Coded.PAQuery

open Laver.Arith (Proof)
open LTF.I
open LTF.D.Internal.Supply (trial5)

set_option maxRecDepth 4096

private theorem selected (r : Lines.Reading) :
    Proof r.selected trial5.lift.lift.lift := by
  rw [context_eq]
  exact selectedTrial _ _ _ _ _ _ _ _

theorem proveDomain (r : Lines.Reading) : restriction.Domain r.selected :=
  domainOfTrial (selected r)

theorem proveForward (r : Lines.Reading) : restriction.Forward r.selected :=
  forwardOfTrial (selected r)

theorem proveReverse (r : Lines.Reading) : restriction.Reverse r.selected :=
  reverseOfTrial (selected r)

/-- The record is chosen before the query time and the two cell codes. -/
theorem law (r : Lines.Reading) : Proof r.selected restriction.law :=
  qualify r (proveDomain r) (proveForward r) (proveReverse r)

#check proveDomain
#check proveForward
#check proveReverse
#check law
#print axioms proveDomain
#print axioms proveForward
#print axioms proveReverse
#print axioms law

end LTF.E.Coded.PAQuery
