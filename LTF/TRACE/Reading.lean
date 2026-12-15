import LTF.C.IdentityAction
import LTF.UG2.TransferReading

namespace LTF.TRACE
open LTF.C.Hilbert LTF.C.Hilbert.C2.Geometry
open LTF.C.Hilbert.Formula
open Descent (I)
open Stage (elt mul)

def firstRow : Rule ready (all 41 (imp (elt 41) (mul I 41 41))) := by
  have h : Seq [ready] ready := Seq.top
  exact ((Seq.mp.liftTree IdAction.leftUnit).mp h.first).intro.proof

def readings : Rule ready Distribution.readings :=
  UG2.readingsFrom total firstRow

#check readings
#print axioms readings
end LTF.TRACE
