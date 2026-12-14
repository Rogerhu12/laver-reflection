import LTF.SUPPLY.OutputInduction
import LTF.SUPPLY.BlankMatrix
import LTF.SUPPLY.BlankNames

/-! The signed internal-code theorem feeds the exact residual
matrix field used by the zero path and the H6 lower assembly. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd

variable {M : Type} [Ops M] [IsPA M]

theorem matrixReads (primitive : PrimitiveStep (M := M)) : Blank.MatrixReads (M := M) := by
  intro c d p e a derived realized numeric
  obtain ⟨v,bound,admissible,positive⟩ := realized
  have input : TranslatePositive.Input a d v :=
    ⟨numeric.2.1,fun j l depth y entry => numeric.lookup bound depth entry⟩
  exact (codeReads primitive p c d a v derived input admissible).1 positive

#print axioms matrixReads
end LTF.SUPPLY.Output
