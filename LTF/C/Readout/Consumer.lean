import LTF.C.Readout.Assembly
import LTF.U1.Assembly
import LTF.I.Assembly

/-! Regression checks on the literal arithmetic matrix and both existing
consumers. The level and table code are hidden by Witness.introduce. -/
namespace LTF.C.Hilbert.Readout.Consumer
open Formula
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

/-- The tree-producing interface for groups building the original U1 inputs. -/
structure CodeTail where
  addition : Tree addLaw
  multiplication : Rule addLaw mulLaw
  exponentiation : Rule mulLaw powLaw
  digits : Rule arithmetic (ex 2 packed)
  uniqueDigit : Rule packed decode
  smallCode : Rule packed Witness.smallCode
  cells : Rule packed Witness.cells
  generator : Rule packed Witness.generator
  distrib : Rule packed Witness.distrib
  large : Rule sized Witness.large
  noEarly : Rule exactCode Witness.noEarly

def fill (t : CodeTail) : CodeInputs where
  totality := Totality.derive
  increment := Increment.derive
  distributivity := Distributive.derive
  noZero := Safe.noZero
  addition := t.addition
  multiplication := t.multiplication
  exponentiation := t.exponentiation
  digits := t.digits
  uniqueDigit := t.uniqueDigit
  smallCode := t.smallCode
  cells := t.cells
  generator := t.generator
  distrib := t.distrib
  large := t.large
  noEarly := t.noEarly

def remaining (t : CodeTail) : Assembly.Remaining decode where
  addition := compile t.addition
  multiplication := compile t.multiplication
  exponentiation := compile t.exponentiation
  digits := compile t.digits
  uniqueDigit := compile t.uniqueDigit
  smallCode := compile t.smallCode
  cells := compile t.cells
  generator := compile t.generator
  distrib := compile t.distrib
  large := compile t.large
  noEarly := compile t.noEarly

/-- Accept the full U1 record as well as the smaller tail. -/
def tail (a : CodeInputs) : CodeTail where
  addition := a.addition
  multiplication := a.multiplication
  exponentiation := a.exponentiation
  digits := a.digits
  uniqueDigit := a.uniqueDigit
  smallCode := a.smallCode
  cells := a.cells
  generator := a.generator
  distrib := a.distrib
  large := a.large
  noEarly := a.noEarly

def viaTapes (a : OrbitInputs) (b : CodeInputs) : Checked Direct.readout :=
  Assembly.readout (Tape.ofOrbitInputs a) (remaining (tail b))

def literal := B.Fm.all 0 (.imp (toB Statement.inductiveAtZero)
  (.imp (toB Direct.enriched) B.sigmaHat.body))

theorem matrix : toB Direct.readout = literal := by
  change B.Fm.all 0 (.imp (toB Statement.inductiveAtZero)
    (.imp (toB Direct.enriched) (toB (fromB B.sigmaHat.body)))) = literal
  unfold literal
  rw [roundtrip]

theorem checkedReadout (a : Tape.PeriodTapes) (b : Assembly.Remaining decode) :
    B.check .zf (Assembly.readout a b).val literal = true := by
  rw [← matrix]
  exact (Assembly.readout a b).property

theorem checkedCode (a : Tape.PeriodTapes) (b : Assembly.Remaining decode) :
    B.Prf .zf (B.tapeCode (Assembly.readout a b).val) literal.code = true := by
  rw [← matrix]
  exact Assembly.accepted a b

theorem pureReadout (a : Tape.PeriodTapes) (b : Assembly.Remaining decode) :
    B.uses (Assembly.readout a b).val = [] :=
  B.pure_uses (B.check_iff.mp (checkedReadout a b)).1

theorem pureUpper (s : Checked Direct.prepared) (a : Tape.PeriodTapes)
    (b : Assembly.Remaining decode) : B.uses (Assembly.upper s a b).tape = [] :=
  B.pure_uses (B.check_iff.mp (Assembly.upper s a b).correct).1

def viaTrees (a : OrbitInputs) (b : CodeTail) : Checked Direct.readout :=
  LTF.U1.Arithmetic.readout a (fill b)

example (g : LTF.U1.Geometry.Inputs) (p : OrbitInputs) (d : CodeTail) :
    LTF.U1.upper g p (fill d) = Direct.withTail (LTF.U1.Geometry.segment g) (viaTrees p d) := rfl

theorem consume (s : Checked Direct.prepared) (a : Tape.PeriodTapes)
    (b : Assembly.Remaining decode) :
    Laver.Arith.PA (.imp LTF.I.reflection Laver.Arith.ltSentence) :=
  LTF.I.upperFromZF (show LTF.I.FixedProof from ⟨Assembly.upper s a b⟩)

#check fill
#check viaTapes
#check viaTrees
#check checkedReadout
#check checkedCode
#check consume
#print axioms fill
#print axioms viaTapes
#print axioms pureReadout
#print axioms pureUpper
#print axioms viaTrees
#print axioms checkedReadout
#print axioms checkedCode
#print axioms consume
end LTF.C.Hilbert.Readout.Consumer
