import LTF.U1.Assembly
import LTF.H.FromL1

/-! Supply U1's fixed pure ZF input to the existing H5 assembly.
The reading, restriction, levels and both proof conversions are those of H5. -/
namespace LTF.U1.H5
open Laver.Arith
open LTF.I.Direct (Recode independent implementation)
open LTF.Endpoint.FromL1 (LowerInputs)

/-- No additional tape or direction of the target is an input. -/
def link (geo : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
    (digits : Arithmetic.CodeInputs) (p : L1.Fixed.Obligations) (h : LowerInputs)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    Endpoint.Remaining :=
  Endpoint.FromL1.remaining p h (U1.upper geo period digits) hc ic

variable (geo : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
  (digits : Arithmetic.CodeInputs) (p : L1.Fixed.Obligations) (h : LowerInputs)
  (hc : Recode independent implementation) (ic : Recode implementation independent)

theorem sameInput : (link geo period digits p h hc ic).c =
    C.Hilbert.Direct.withTail (Geometry.segment geo) (Arithmetic.readout period digits) := rfl

theorem checked : B.check .zf (link geo period digits p h hc ic).c.tape
    (B.X.upper B.embedding B.sigmaHat) = true :=
  (link geo period digits p h hc ic).c.correct

theorem pureTape : B.uses (link geo period digits p h hc ic).c.tape = [] :=
  B.pure_uses (B.check_iff.mp (checked geo period digits p h hc ic)).1

theorem generated : B.BasicPR (B.d (link geo period digits p h hc ic).c) ∧ ∀ k,
    B.Prf_TE (B.d (link geo period digits p h hc ic).c k) (B.sigmaCode k) = true ∧
    B.uses (B.generate (link geo period digits p h hc ic).c k) = [k+2] :=
  B.concrete_numeric (link geo period digits p h hc ic).c

example (g : Geometry.Inputs) (o : Arithmetic.OrbitInputs) (k : Arithmetic.CodeInputs)
    (ps : L1.Fixed.Obligations) (d : LowerInputs)
    (fwd : Recode independent implementation) (rev : Recode implementation independent) :
    PA (.imp I.reflection ltSentence) :=
  I.upperFromZF ⟨(link g o k ps d fwd rev).c⟩

example (g : Geometry.Inputs) (o : Arithmetic.OrbitInputs) (k : Arithmetic.CodeInputs)
    (ps : L1.Fixed.Obligations) (d : LowerInputs)
    (fwd : Recode independent implementation) (rev : Recode implementation independent) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Endpoint.endpoint (link g o k ps d fwd rev)

#check (link : Geometry.Inputs → Arithmetic.OrbitInputs → Arithmetic.CodeInputs →
  L1.Fixed.Obligations → LowerInputs → Recode independent implementation → Recode implementation independent →
  Endpoint.Remaining)
#check (Endpoint.endpoint : Endpoint.Remaining →
  Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms link
#print axioms sameInput
#print axioms checked
#print axioms pureTape
#print axioms generated
#print axioms Endpoint.endpoint

end LTF.U1.H5
