import LTF.UD1.Audit
import LTF.UP1.Audit
import LTF.C.Readout.Audit
import LTF.JOIN.Audit
import LTF.A.Period

/-! P01–P09 and D01–D15 share the entire original rank, orbit and code.
The threshold in slot 0 remains free until the original outer closure. -/
namespace LTF.PERIOD
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open LTF.C.Hilbert.Readout

/-- D01–D04 use C3's checked construction. Every later field retains
UD1's full code, both lookup directions and first-zero exclusion. -/
def digits : CodeInputs := Consumer.fill (Consumer.tail UD1.inputs)

example : digits.totality = Totality.derive := rfl
example : digits.increment = Increment.derive := rfl
example : digits.distributivity = Distributive.derive := rfl
example : digits.noZero = Safe.noZero := rfl
example : digits.addition = UD1.inputs.addition := rfl
example : digits.digits = UD1.inputs.digits := rfl
example : digits.uniqueDigit = UD1.inputs.uniqueDigit := rfl
example : digits.noEarly = UD1.inputs.noEarly := rfl

/-- The least orbit return, the first-row period, the table exponent
and the threshold are bound in this order. -/
def measurement := ex 70 (ex 71 (ex 1 (ex 72 sized)))

def measureAll : Rule orbit measurement := by
  have c : Rule counted measured := measure UP1.periodInputs
  have n : Rule measured (ex 1 (ex 72 sized)) :=
    cut UP1.periodInputs.exponent (Stage.liftEx 1 UP1.periodInputs.bound)
  have a : Rule (conj orbit length) (ex 71 (ex 1 (ex 72 sized))) :=
    cut UP1.periodInputs.row (Stage.liftEx 71 (cut c n))
  exact cut UP1.periodInputs.first (Stage.liftEx 70 a)

def exactTable (d : CodeInputs) : Rule sized (ex 2 exactCode) :=
  cut (applyLaws d) (cut d.digits (Stage.liftEx 2 (keep d.uniqueDigit)))

def codeAndBound : Rule sized (ex 2 (conj exactCode Witness.witnesses)) :=
  cut (applyLaws digits) (cut digits.digits
    (Stage.liftEx 2 (both (keep digits.uniqueDigit) (certificate digits))))

/-- The same 2 occurs in encode, decode and all arithmetic tests. -/
def allWitnesses : Rule orbit
    (ex 70 (ex 71 (ex 1 (ex 72 (ex 2 (conj exactCode Witness.witnesses)))))) :=
  cut measureAll (Stage.liftEx 70 (Stage.liftEx 71
    (Stage.liftEx 1 (Stage.liftEx 72 codeAndBound))))

def readTree : Tree Direct.readout := Arithmetic.readTree UP1.periodInputs digits
def readout : Checked Direct.readout := compile readTree

def viaTapes : Checked Direct.readout := Consumer.viaTapes UP1.periodInputs digits
def viaOriginalTrees : Checked Direct.readout := Arithmetic.readout UP1.periodInputs UD1.inputs

theorem checkedReadout : B.check .zf readout.val (toB Direct.readout) = true := readout.property

theorem checkedTapes : B.check .zf viaTapes.val Consumer.literal = true :=
  Consumer.checkedReadout (Tape.ofOrbitInputs UP1.periodInputs)
    (Consumer.remaining (Consumer.tail digits))

theorem pureReadout : B.uses readout.val = [] :=
  B.pure_uses (B.check_iff.mp checkedReadout).1

/-- No orbit, period, coding or lookup rule is supplied by the caller. -/
def upper (g : Geometry.Inputs) : B.UpperInput := U1.upper g UP1.periodInputs digits

example (g : Geometry.Inputs) :
    upper g = Direct.withTail (Geometry.segment g) readout := rfl

theorem checkedUpper (g : Geometry.Inputs) :
    B.check .zf (upper g).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (upper g).correct

theorem consume (g : Geometry.Inputs) :
    Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  I.upperFromZF (show I.FixedProof from ⟨upper g⟩)

/-- The independent target additionally needs the tape writer for this
particular upper input. It is tracked separately by EXPORT. -/
theorem independent (g : Geometry.Inputs) (writer : A.Period.Tape (upper g)) :
    Laver.Arith.PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  A.Period.upper (upper g) writer

def joinedUpper (g : JOIN.GeometryRest) : B.UpperInput :=
  JOIN.upper g (Consumer.tail UD1.inputs)

theorem joinedConsumer (g : JOIN.GeometryRest) :
    Laver.Arith.PA (.imp I.reflection Laver.Arith.ltSentence) :=
  JOIN.consume g (Consumer.tail UD1.inputs)

#check digits
#check measureAll
#check codeAndBound
#check allWitnesses
#check readTree
#check upper
#check consume
#check independent
#check joinedUpper
#check joinedConsumer
#print axioms digits
#print axioms measureAll
#print axioms codeAndBound
#print axioms allWitnesses
#print axioms checkedReadout
#print axioms checkedTapes
#print axioms pureReadout
#print axioms checkedUpper
#print axioms consume
#print axioms independent
#print axioms joinedConsumer
end LTF.PERIOD
