import LTF.EXPORT.SchemeNumerals
import LTF.EXPORT.SchemeBody

/-! The exact same-index scheme bridge. Every implication is compiled
to independent rows, and the independent scheme equation uses the
original u and the unchanged internal index carried by its numeral tape. -/
namespace LTF.EXPORT.Scheme
open Laver.Arith (Term)
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

theorem link : B.Recode.SchemeLink M := by
  intro n ρ k a b tick u w digits
  have number := (SchemeNumerals.numeralLink ρ k a b tick digits).1
  have named := (ticketNamed ρ k a b tick).1
  refine ⟨SchemeCode.independentInstance u,SchemeCode.equation u,?_⟩
  rw [SchemeCode.packed_value]
  exact (Implies.pack (num 0) number SchemeBody.body
    (named.2.1.arrow (literalSelf B.embedding.body).not)).2.2

theorem rows : B.Recode.SchemeRows M := B.Recode.schemeRows link

#check link
#check rows
#print axioms link
#print axioms rows

end LTF.EXPORT.Scheme
