import LTF.Transfer.Use

namespace LTF.Transfer
open LTF.A.Model hiding slot
open LaverReflection (prfTE)

theorem translatedAligned : TranslateAligned := by
  intro A _ b a d u q
  exact Iff.rfl

theorem pureAligned : Aligned prfTE := by
  intro A _ b a d u q
  exact Iff.rfl

#print axioms translatedAligned
#print axioms pureAligned
end LTF.Transfer
