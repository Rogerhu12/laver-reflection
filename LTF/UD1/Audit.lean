import LTF.UD1.Assembly
import LTF.I.Assembly

namespace LTF.UD1.Audit
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

def D01 : Rule sized total := totality
def D02 : Rule sized Arithmetic.next := increment
def D03 : Rule sized ld := distributivity totality
def D04 : Rule sized safeRow := noZero
def D05 : Tree addLaw := addition
def D06 : Rule addLaw mulLaw := multiplication
def D07 : Rule mulLaw powLaw := exponentiation
def D08 : Rule arithmetic (ex 2 packed) := digits
def D09 : Rule packed decode := ReadDigit.uniqueDigit
def D10 : Rule packed Witness.smallCode := Small.smallCode
def D11 : Rule packed Witness.cells := cells
def D12 : Rule packed Witness.generator := StepValue.generator
def D13 : Rule packed Witness.distrib := Square.distrib
def D14 : Rule sized Witness.large := Powers.large powerLaw
def D15 : Rule exactCode Witness.noEarly := Exclusion.noEarly

example : CodeInputs := inputs
example : Rule packed Witness.witnesses := certificate inputs
example : Rule sized goal := toSigma inputs
example : OrbitInputs → Checked Direct.readout := fun o => readout o inputs
example : Geometry.Inputs → OrbitInputs → B.UpperInput := UD1.upper

variable (g : Geometry.Inputs) (o : OrbitInputs)
example : UD1.upper g o = U1.upper g o inputs := rfl
example : UD1.upper g o = Direct.withTail (Geometry.segment g) (readout o inputs) := rfl

theorem verifies : B.check .zf (UD1.upper g o).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (UD1.upper g o).correct

theorem consume (geo : Geometry.Inputs) (period : OrbitInputs) :
    Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨UD1.upper geo period⟩)

#print axioms D01
#print axioms D02
#print axioms D03
#print axioms D04
#print axioms D05
#print axioms D06
#print axioms D07
#print axioms D08
#print axioms D09
#print axioms D10
#print axioms D11
#print axioms D12
#print axioms D13
#print axioms D14
#print axioms D15
#check inputs
#check UD1.upper
#print axioms inputs
#print axioms UD1.upper
#print axioms verifies
#print axioms consume
end LTF.UD1.Audit
