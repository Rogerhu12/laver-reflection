import LTF.Transfer.Slots
import LTF.HUGE.Theory

/-! The two comparison proofs are independent mathematical inputs.
The reflection corollary uses the existing closed PA equivalence. -/
namespace LTF.HUGE
open Laver.Arith (PA)
open LaverReflection (prfTE)
open LTF.Transfer
open LTF.A.Model

theorem schemeAligned : Aligned prfHuge := by
  apply tapeAligned (R := hugeRule)
  refine pairRows (U := choiceRow) (proofParts (R := hugeTheorem) ?_) ?_
  · intro A _ e f b l c i r
    simp only [hugeTheorem, Sequence.e_some, Sequence.e_and, Sequence.e_or, Sequence.e_eq]
    rfl
  · intro A _ e f b l c i r
    exact Iff.rfl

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
