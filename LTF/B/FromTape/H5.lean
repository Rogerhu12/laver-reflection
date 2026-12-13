import LTF.B.FromTape.Recognized
import LTF.U1.Link

/-! Fill the forward conversion using the same data already required
by the upper implication. The only exposed endpoint remains H5's.
The reverse conversion is not manufactured by this adapter. -/
namespace LTF.B.FromTape
open LTF.I.Direct (Recode independent implementation)
open LTF.Endpoint (Remaining)
open LTF.Endpoint.FromL1 (LowerInputs)

def assemble (o : L1.Fixed.Obligations) (l : LowerInputs) (c : UpperInput)
    (ic : Recode implementation independent) : Remaining :=
  Endpoint.FromL1.remaining o l c (hc c) ic

theorem sameInput (o : L1.Fixed.Obligations) (l : LowerInputs) (c : UpperInput)
    (ic : Recode implementation independent) :
    (assemble o l c ic).c = c := rfl

def fromUpper (g : U1.Geometry.Inputs) (p : U1.Arithmetic.OrbitInputs)
    (k : U1.Arithmetic.CodeInputs) (o : L1.Fixed.Obligations) (l : LowerInputs)
    (ic : Recode implementation independent) : Remaining :=
  U1.H5.link g p k o l (hc (U1.upper g p k)) ic

example (g : U1.Geometry.Inputs) (p : U1.Arithmetic.OrbitInputs)
    (k : U1.Arithmetic.CodeInputs) (o : L1.Fixed.Obligations) (l : LowerInputs)
    (ic : Recode implementation independent) :
    (fromUpper g p k o l ic).c = U1.upper g p k := rfl

example (o : L1.Fixed.Obligations) (l : LowerInputs) (c : UpperInput)
    (ic : Recode implementation independent) :
    Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Endpoint.endpoint (assemble o l c ic)

#check (hc : UpperInput → Recode independent implementation)
#check (Endpoint.endpoint : Remaining → Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#check assemble
#check fromUpper
#print axioms hc
#print axioms assemble
#print axioms fromUpper
end LTF.B.FromTape
