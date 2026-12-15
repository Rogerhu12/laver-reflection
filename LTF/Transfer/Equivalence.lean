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

theorem measures : PA (EquivAr prfHuge prfPlus) := conversions.measures
theorem arithmetic : PA (EquivAr prfHuge prfTE) := (comparison conversions).1
theorem reflection_iff : PA (.iff LaverReflection.LT RFNHuge) :=
  (comparison conversions).2

#check (arithmetic : PA (EquivAr HUGE.prfHuge LaverReflection.prfTE))
#check (reflection_iff : PA (.iff LaverReflection.LT (reflection HUGE.prfHuge)))
#print axioms conversions
#print axioms measures
#print axioms arithmetic
#print axioms reflection_iff
end LTF.Transfer
