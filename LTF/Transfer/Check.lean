import LTF.Transfer.Statement
import LTF.GROWTH.Domination

/-! Compare each object-language formula before using any of the
five mathematical results. No weakening of the antecedent or change
of slots is permitted by these definitional equalities. -/
namespace LTF.Transfer.Statement
open LTF.HUGE (prfHuge)
open LTF.GROWTH.Machine (verifier)

theorem proofs : same = EquivAr prfHuge LaverReflection.prfTE := rfl
theorem reflective : soundness = HUGE.RFNHuge := rfl
theorem matrix : witness = GROWTH.Bound prfHuge := rfl
theorem computation : program verifier = GROWTH.Program.domination prfHuge := rfl

#print axioms proofs
#print axioms reflective
#print axioms matrix
#print axioms computation
end LTF.Transfer.Statement
