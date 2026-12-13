import LTF.UG2.ApplyAgreement
import LTF.UG2.ApplyRead
import LTF.UG2.ApplyPreserve
import LTF.UG2.ApplyCover

/-! G18. The input to bounded transfer is discharged by the four
compiled instances of the elementary formula. The only graph lemmas
required by the consumer are totality and the row of the identity. -/
namespace LTF.UG2
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Descent (I)
open Stage (elt mul)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def fixedTransfers : InternalTests.Input := by
  have d : Rule (valid 73 106) InternalTests.matrix :=
    both AppliedFormula.agreement (both (both AppliedFormula.read AppliedFormula.preserve)
      AppliedFormula.cover)
  have h : Seq [conj layered (valid 73 106)] (conj layered (valid 73 106)) := Seq.top
  exact ((Seq.mp.liftTree d).mp h.second).intro.proof

def readingsFrom (t : Rule ready Stage.total)
    (l : Rule ready (all 41 (imp (elt 41) (mul I 41 41)))) :
    Rule ready Distribution.readings :=
  Representatives.readings t l (InternalTests.transfer fixedTransfers)

#check readingsFrom
#print axioms readingsFrom

end LTF.UG2
