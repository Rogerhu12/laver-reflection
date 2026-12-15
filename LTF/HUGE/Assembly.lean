import LTF.Transfer.Slots
import LTF.HUGE.Decode
import LTF.B.FromTape.Source

/-! The two comparison proofs are independent mathematical inputs.
The reflection corollary uses the existing closed PA equivalence. -/
namespace LTF.HUGE
open Laver.Arith (PA)
open LaverReflection (prfTE)
open LTF.Transfer
open LTF.A.Model

theorem pureAligned : Aligned prfTE := by
  apply tapeAligned (R := LaverReflection.proofRule)
  intro A _ e f b l c i r
  exact (B.FromTape.Source.rule_iff (Sequence.stack e b l c i r)).trans
    (Rows.decodesPure (Sequence.stack f b l c i r)).symm

theorem schemeAligned : Aligned prfHuge := by
  apply tapeAligned (R := hugeRule)
  intro A _ e f b l c i r
  exact (Rows.Five.decodes_H (Sequence.stack e b l c i r)).trans
    (Rows.decodes_H (Sequence.stack f b l c i r)).symm

def Measures := PA (EquivAr prfHuge prfPlus)
def ChoiceRemoval := PA (EquivAr prfPlus prfTE)

theorem arithmeticOf (hugeToPlus : Measures) (removeChoice : ChoiceRemoval) :
    PA (EquivAr prfHuge prfTE) :=
  throughChoice hugeToPlus removeChoice

theorem reflectionOf (hugeToPlus : Measures) (removeChoice : ChoiceRemoval) :
    PA (.iff LaverReflection.LT RFNHuge) :=
  withTransfers translatedAligned schemeAligned pureAligned hugeToPlus removeChoice

#check (reflectionOf : Measures → ChoiceRemoval → PA (.iff LaverReflection.LT RFNHuge))
#print axioms arithmeticOf
#print axioms reflectionOf
end LTF.HUGE
