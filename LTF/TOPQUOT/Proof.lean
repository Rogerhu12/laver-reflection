import LTF.TOPBACK.Finish
import LTF.DESCENT.ArithmeticJoint

/-! Use the projected reading of the very same trial at the original
rejected formula and assignment. All indices here belong to the
arbitrary PA model in the lower-direction argument. -/
namespace LTF.TOPQUOT
open Laver.Arith

theorem supply : TOPBACK.Supply := by
  intro M _ _ b a D q _ fail bad k c _ _
  obtain ⟨V,d,t,h,L,geometry,matrix⟩ := DESCENT.Digit.paired fail bad
  exact ⟨⟨V,d,t,h,L,geometry,matrix k c⟩⟩

theorem proof : PA (Form.iff LaverReflection.LT LaverReflection.RFN) :=
  TOPBACK.finish supply

#check (proof : PA (Form.iff LaverReflection.LT LaverReflection.RFN))
#print axioms supply
#print axioms proof
end LTF.TOPQUOT
