import LTF.A.Henkin
import LTF.A.HoldsSound
import LTF.A.HoldsComplete
import LTF.A.Interpret
import LTF.A.Matrix

/-!
# The uniform partial truth equation

The metatheory fixes only the finite syntax. Parameters, term values,
quantifier intervals, and evaluation cutoffs all range over the model.
Completeness returns derivations in the original first-order calculus.
-/
namespace LTF.A
open Laver.Arith (PA Form BForm matrix ltSentence)

namespace Model

theorem holds_iff {M : Type} [Ops M] [IsPA M] {n : Nat} (e : Fin n → M) (p : Bd n) :
    Holds (num p.code) (pack e) ↔ bv e p :=
  ⟨holds_sound e p,holds_complete e p⟩

theorem valid_matrixLaw (p : BForm 3) :
    Valid (Outer.MatrixLaw (encodeBd p).code p.toForm) :=
  valid_matrixLaw_of_interpretation p (fun _ _ _ => sat_bdTruth)
    (fun _ _ _ e => holds_iff e (encodeBd p))

end Model

namespace Outer

theorem dropTwo : PA DropTwo := Model.completeness Model.valid_dropTwo

theorem matrixLaw (p : BForm 3) : PA (MatrixLaw (encodeBd p).code p.toForm) :=
  Model.completeness (Model.valid_matrixLaw p)

theorem matrixEquation : PA MatrixEquation := matrixLaw matrix

/-- One closed PA proof with the exponent universally bound. -/
theorem truthEquation : PA TruthEquation := truth_of_matrix dropTwo matrixEquation

theorem upper_of_generated (B : Backend) (gen : PA (Generated B)) :
    PA (.imp (RFN B) ltSentence) := upper B gen truthEquation

end Outer
end LTF.A
