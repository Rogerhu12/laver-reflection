import LTF.EXPORT.SchemeBodyAlignment
import LTF.EXPORT.Ground
import LTF.EXPORT.SchemeLogic

/-! Replay the fixed body implication with the independent checker.
The ordinary finite ZF tree is consumed by the exact closed compiler. -/
namespace LTF.EXPORT.SchemeBody
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
open LTF.EXPORT.SchemeCode
variable {M : Type} [Ops M] [IsPA M]

theorem body : Implies (num Reify.body.code : M) (num B.embedding.body.code) := by
  refine ⟨literalFormed _,literalFormed _,?_⟩
  have h := Ground.closedRows (M := M) tapeCheck
  rw [codeArrow] at h
  exact h

#check body
#print axioms body
end LTF.EXPORT.SchemeBody
