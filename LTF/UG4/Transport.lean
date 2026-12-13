import LTF.UG4.Instantiate
import LTF.UG4.Observe

namespace LTF.UG4
open LTF.C.Hilbert LTF.U1
open Transfer.Syntax

/-- G42 for the actual restriction F, with both tests checked on the
same transported tuple and the same two truth sets. -/
def transport : Rule Geometry.system Diagonal.transport :=
  Transfer.Shape.fromShapes (observeHit hitCode) (observeAbsence absenceCode)

#check transport
#print axioms transport

end LTF.UG4
