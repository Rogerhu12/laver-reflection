import LTF.U1.Assembly
import LTF.UD1.Total
import LTF.UD1.Index
import LTF.UD1.FirstZero
import LTF.UD1.IterLaws
import LTF.UD1.Pack
import LTF.UD1.ReadDigit
import LTF.UD1.SmallCode
import LTF.UD1.Cells
import LTF.UD1.Generator
import LTF.UD1.Distribute
import LTF.UD1.CompareSize
import LTF.UD1.NoEarly

namespace LTF.UD1
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout
open OpenB (read)

def powerLaw : Tree powLaw := exponentiation.mp (multiplication.mp addition)

def inputs : CodeInputs where
  totality := totality
  increment := increment
  distributivity := distributivity totality
  noZero := noZero
  addition := addition
  multiplication := multiplication
  exponentiation := exponentiation
  digits := digits
  uniqueDigit := ReadDigit.uniqueDigit
  smallCode := Small.smallCode
  cells := cells
  generator := StepValue.generator
  distrib := Square.distrib
  large := Powers.large powerLaw
  noEarly := Exclusion.noEarly

def upper (g : Geometry.Inputs) (o : OrbitInputs) : B.UpperInput := U1.upper g o inputs

end LTF.UD1
