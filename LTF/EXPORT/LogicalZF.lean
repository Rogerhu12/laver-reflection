import LTF.EXPORT.LogicalFixed
import LTF.EXPORT.LogicalZFSchemes

namespace LTF.EXPORT.Logical
open LTF.A.Model LTF.B.Recode
variable {M : Type} [Ops M] [IsPA M]

/-- Every standard pure-ZF axiom is proved by the independent checker.
The model and all tape witnesses remain arbitrary internal numbers. -/
theorem zfAxioms (z : B.ZAx) : Built (num z.form.code : M) := by
  cases z with
  | ext => exact extensionalityBuilt
  | empty => exact emptyBuilt
  | pair => exact pairBuilt
  | union => exact unionBuilt
  | power => exact powerBuilt
  | infinity => exact infinityBuilt
  | foundation => exact foundationBuilt
  | sep p => exact separationBuilt p
  | repl p => exact replacementBuilt p

end LTF.EXPORT.Logical

#print axioms LTF.EXPORT.Logical.zfAxioms
