import LTF.UP1.Assembly
import LTF.I.Assembly

namespace LTF.UP1.Audit
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1.Arithmetic
open Laver.Arith

-- Field order and open slot scopes match Arithmetic.readOrbit.
example : U1.Rule orbit (ex 70 (conj orbit length)) := periodInputs.first
example : U1.Rule (conj orbit length) (ex 71 counted) := periodInputs.row
example : U1.Rule counted initial := periodInputs.identity
example : U1.Rule counted halves := periodInputs.half
example : U1.Rule families classified := periodInputs.classify
example : U1.Rule families (all 115 firstRow) := periodInputs.rowImage
example : U1.Rule families shorter := periodInputs.shrink
example : U1.Rule measured (ex 1 (conj measured level)) := periodInputs.exponent
example : U1.Rule (conj measured level) (ex 72 sized) := periodInputs.bound

example : U1.Rule counted measured := measure periodInputs
example : CodeInputs → U1.Rule orbit goal := readOrbit periodInputs
example : CodeInputs → Checked Direct.readout := readout periodInputs
example : U1.Geometry.Inputs → CodeInputs → B.UpperInput := UP1.upper

variable (g : U1.Geometry.Inputs) (d : CodeInputs)
example : UP1.upper g d = U1.upper g periodInputs d := rfl

theorem checkedInput : B.check .zf (UP1.upper g d).tape
    (B.X.upper B.embedding B.sigmaHat) = true := (UP1.upper g d).correct

theorem consume (geo : U1.Geometry.Inputs) (digits : CodeInputs) :
    PA (.imp I.reflection ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨UP1.upper geo digits⟩)

#check UP1.first
#check UP1.row
#check UP1.identity
#check UP1.half
#check UP1.classify
#check UP1.rowImage
#check UP1.shrink
#check UP1.exponent
#check UP1.bound
#check periodInputs
#check UP1.upper
#check checkedInput
#check consume
#print axioms UP1.first
#print axioms UP1.row
#print axioms UP1.identity
#print axioms UP1.half
#print axioms UP1.classify
#print axioms UP1.rowImage
#print axioms UP1.shrink
#print axioms UP1.exponent
#print axioms UP1.bound
#print axioms periodInputs
#print axioms UP1.upper
#print axioms checkedInput
#print axioms consume

end LTF.UP1.Audit
