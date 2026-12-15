import LTF.Transfer.Forward
import LTF.HUGE.CollapseStatement

/-! Equivalence of the three proof predicates on the very same
closed arithmetic translation. The huge axioms form a scheme,
with one positive numeral on each application. -/
namespace LTF.Transfer
open Laver.Arith (PA)
open LaverReflection (prfTE)
open LTF.HUGE (prfHuge RFNHuge)

theorem conversions : Comparison :=
  ⟨remove,HUGE.Standard.derivedTape,HUGE.Standard.collapseTape⟩

/-- The two theories with choice agree on every pure set-theory
conclusion. Only the passage to the theory without choice needs
the restriction to translated arithmetic sentences. -/
theorem setSentences : PA (HUGE.PureEquiv prfHuge prfPlus) :=
  HUGE.Standard.comparison HUGE.Standard.seed HUGE.Standard.collapse

theorem measures : PA (EquivAr prfHuge prfPlus) := conversions.measures
theorem arithmetic : PA (EquivAr prfHuge prfTE) := (comparison conversions).1
theorem reflection_iff : PA (.iff LaverReflection.LT RFNHuge) :=
  (comparison conversions).2

#check (setSentences : PA (HUGE.PureEquiv HUGE.prfHuge prfPlus))
#check (arithmetic : PA (EquivAr HUGE.prfHuge LaverReflection.prfTE))
#check (reflection_iff : PA (.iff LaverReflection.LT (reflection HUGE.prfHuge)))
#print axioms conversions
#print axioms setSentences
#print axioms measures
#print axioms arithmetic
#print axioms reflection_iff
end LTF.Transfer
