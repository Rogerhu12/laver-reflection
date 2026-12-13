import LTF.C.Readout.Totality
import LTF.C.Readout.Increment
import LTF.C.Readout.Distributive
import LTF.C.Readout.Safe
import LTF.C.Readout.Reverse
import LTF.C.Readout.Reuse

/-! Shared elimination of the predecessor and the actual U1 consumer. -/
namespace LTF.C.Hilbert.Readout.Assembly
open Formula
open LTF.U1 (Rule cut both keep)
open LTF.U1.Arithmetic

/-- D01–D03 are derived under a single witness for the predecessor.
Discharge it before conjoining the original level in slot 1. -/
def table : Rule sized (conj total (conj next ld)) :=
  cut Interval.atSize (LTF.U1.forgetOne 1 (by decide)
    (both Totality.localRule (both Increment.localRule Distributive.localRule)))

def indexTable : Rule sized indexed := by
  have h : Seq [sized] sized := Seq.top
  have t := (Seq.mp.liftTree table).mp h
  have n := (Seq.mp.liftTree Safe.noZero).mp h
  exact (Seq.pair h (Seq.pair t.first (Seq.pair t.second.first
    (Seq.pair t.second.second n)))).intro.proof

def indexTape : Tape.Arrow sized indexed := compile indexTable

theorem verified : B.Prf .zf (code indexTable) (toB (imp sized indexed)).code = true :=
  checked indexTable

/-- D05–D15. D09 may be delivered either verbatim or as digit functionality. -/
structure Remaining (d : Formula) where
  addition : Checked addLaw
  multiplication : Tape.Arrow addLaw mulLaw
  exponentiation : Tape.Arrow mulLaw powLaw
  digits : Tape.Arrow arithmetic (ex 2 packed)
  uniqueDigit : Tape.Arrow packed d
  smallCode : Tape.Arrow packed Witness.smallCode
  cells : Tape.Arrow packed Witness.cells
  generator : Tape.Arrow packed Witness.generator
  distrib : Tape.Arrow packed Witness.distrib
  large : Tape.Arrow sized Witness.large
  noEarly : Tape.Arrow exactCode Witness.noEarly

def complete {d : Formula} (a : Remaining d)
    (f : Tape.Arrow packed d → Tape.Arrow packed decode) : Tape.CodeTapes where
  totality := Totality.tape
  increment := Increment.tape
  distributivity := Distributive.tape
  noZero := Safe.tape
  addition := a.addition
  multiplication := a.multiplication
  exponentiation := a.exponentiation
  digits := a.digits
  uniqueDigit := f a.uniqueDigit
  smallCode := a.smallCode
  cells := a.cells
  generator := a.generator
  distrib := a.distrib
  large := a.large
  noEarly := a.noEarly

private def build (a : Tape.CodeTapes) : Tape.Digits :=
  let t : Tape.Arrow sized arithmetic := Tape.both indexTape (Tape.weaken sized (Tape.lawsTape a))
  Tape.chain t (Tape.chain a.digits (Tape.lift 2 (Tape.certificate a)))

def digits (a : Remaining decode) : Tape.Digits :=
  build (complete a id)

def digitsOfFunctional (a : Remaining Reverse.functional) : Tape.Digits :=
  build (complete a Reverse.tape)

def readout (p : Tape.PeriodTapes) (d : Remaining decode) : Checked Direct.readout :=
  Tape.readout (Tape.periodTape p) (digits d)

def upper (s : Checked Direct.prepared) (p : Tape.PeriodTapes) (d : Remaining decode) :
    B.UpperInput :=
  Direct.withStages s (readout p d)

example (s : Checked Direct.prepared) (p : Tape.PeriodTapes) (d : Remaining decode) :
    upper s p d = Tape.upper s (Tape.periodTape p) (digits d) := rfl

theorem accepted (p : Tape.PeriodTapes) (d : Remaining decode) :
    B.Prf .zf (B.tapeCode (readout p d).val) (toB Direct.readout).code = true :=
  Tape.verified (Tape.periodTape p) (digits d)

#check indexTape
#check digits
#check digitsOfFunctional
#check readout
#check upper
#print axioms verified
#print axioms digitsOfFunctional
#print axioms accepted
#print axioms upper
end LTF.C.Hilbert.Readout.Assembly
