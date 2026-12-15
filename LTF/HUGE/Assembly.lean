import LTF.Transfer.Slots
import LTF.HUGE.Theory

/-! The two comparison proofs are independent mathematical inputs.
The reflection corollary uses the existing closed PA equivalence. -/
namespace LTF.HUGE
open Laver.Arith (PA)
open LaverReflection (prfTE)
open LTF.Transfer

theorem schemeAligned : Aligned prfHuge := by
  intro A _ b a d u q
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
