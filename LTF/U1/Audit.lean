import LTF.C.GuardedGeometry
import LTF.U1.Assembly
import LTF.U1.Obstruction
import LTF.I.Assembly

namespace LTF.U1.Audit
open LTF.C.Hilbert
open Laver.Arith

variable (geo : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
  (digits : Arithmetic.CodeInputs)

example : Geometry.Inputs → Checked Direct.segmentInput := Geometry.segment
example : Arithmetic.OrbitInputs → Arithmetic.CodeInputs → Checked Direct.readout :=
  Arithmetic.readout

example : Geometry.Inputs → Arithmetic.OrbitInputs → Arithmetic.CodeInputs → B.UpperInput :=
  upper

example : upper geo period digits =
    Direct.withTail (Geometry.segment geo) (Arithmetic.readout period digits) := rfl

theorem checkedInput : B.check .zf (upper geo period digits).tape
    (B.X.upper B.embedding B.sigmaHat) = true :=
  (upper geo period digits).correct

/-- Consumption by the exact shared PA endpoint. -/
theorem consume (g : Geometry.Inputs) (p : Arithmetic.OrbitInputs)
    (d : Arithmetic.CodeInputs) : PA (.imp I.reflection ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨upper g p d⟩)

example : Checked (Formula.closed (Formula.imp Guard.unguarded
    (Formula.neg (Formula.conj (Guard.old 3) Guard.result)))) := Junk.regression

/-- G23 is now supplied for precisely the ticket used by interpolation. -/
def recognition : Rule Geometry.ticket Guard.guarded := C2.Geometry.recognize
example : Rule Geometry.ticket Height.recognize := recognition
#print axioms recognition

#check Junk.contradictionTree
#print axioms Junk.regression
#check Geometry.recovered
#check Geometry.interpolate
#check Geometry.graphStep
#check Geometry.orbitStep
#check Geometry.criticalStep
#check Geometry.segment
#check Guard.necessary
#check Guard.useGuard
#check Guard.unique
#check Arithmetic.secondTraversal
#check Arithmetic.measure
#check Arithmetic.certificate
#check Arithmetic.readTree
#check Arithmetic.readout
#check upper
#check checkedInput
#check consume
#print axioms Guard.unique
#print axioms Guard.useGuard
#print axioms upper
#print axioms checkedInput
#print axioms consume

end LTF.U1.Audit
