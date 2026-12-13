import LTF.U1.Geometry
import LTF.U1.Readout

namespace LTF.U1
open LTF.C.Hilbert

/-- The only output of the U1 construction. In particular the argument
types contain neither of the final tapes. -/
def upper (geo : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
    (digits : Arithmetic.CodeInputs) : B.UpperInput :=
  Direct.withTail (Geometry.segment geo) (Arithmetic.readout period digits)

end LTF.U1
