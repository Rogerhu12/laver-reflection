import LTF.SUPPLY.OutputCases
import LTF.SUPPLY.OutputBounds
import LTF.SUPPLY.OutputReading
import LTF.SUPPLY.MatrixRelations
import LTF.SUPPLY.MatrixQuantifiers
import LTF.SUPPLY.BlankAssembly

/-! Close the uniform matrix field and the zero-path H6 supply.
The final lower consumer retains only the eight original fields
outside this group. No matrix, residual or coverage field is assumed. -/
namespace LTF.SUPPLY.Output
open LTF.A.Model
open LTF.I.Translate LTF.I.Translate.Internal LTF.I.Translate.PAInd
open LTF.SUPPLY.TranslateFinite (Reflection)

variable {M : Type} [Ops M] [IsPA M]

theorem bottomReflection (e : M) : Reflection (botCode M) e False := by
  constructor
  · intro yes
    obtain ⟨x,_,_,v,next,no⟩ :=
      H6.Free.selectorCounter (H6.Free.negativeOfNeg yes)
    exact (H6.Free.equality next.1.1 next.1.1).2.mp no rfl
  · exact fun _ falsehood => falsehood

/-- Every primitive constructor reads both signs. The bounded
quantifier uses the actual strict target-code bound for its body. -/
theorem primitiveStep : PrimitiveStep (M := M) := by
  intro p ih primitive c d a e derived input admissible
  cases invertMatrixExact derived with
  | eq x y q r left right out =>
    rw [out]
    exact MatrixRelations.equality left right input admissible
  | mem x y q r left right out =>
    rw [out]
    exact MatrixRelations.membership left right input admissible
  | imp x y q r left right out =>
    obtain ⟨i,s,shape⟩ := primitive
    exact (bin_ne_unary (i := 3) (j := 2) (by decide) q r (bin 4 i s)
      (out.symm.trans shape)).elim
  | both x y q r left right out =>
    obtain ⟨i,s,shape⟩ := primitive
    exact (conj_ne_negAll q r i s (out.symm.trans shape)).elim
  | bot out =>
    rw [out]
    exact (bottomReflection e).congr (Source.bot a).truth.symm
  | all x y q r left right out =>
    have smaller : lt r p := by
      rw [out]
      exact (allBounds d q r).2
    rw [out]
    exact MatrixQuantifiers.allHolds left right (ih r smaller) input admissible
  | ex x y q r left right out =>
    have smaller : lt r p := by
      rw [out]
      exact (exBounds d q r).2
    rw [out]
    exact MatrixQuantifiers.existsHolds left right (ih r smaller) input admissible

/-- Uniform over all internally derived matrices and numerical
assignments of arbitrary internal length in this PA model. -/
theorem closedMatrixReads : Blank.MatrixReads (M := M) :=
  matrixReads primitiveStep

theorem closedMatrixInput : Blank.MatrixInput := by
  intro N o pa
  exact closedMatrixReads (M := N)

open Laver.Arith
open LTF.H6 LTF.H6.Pieces
open LTF.I.Lines (Reading)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)

theorem closedCover :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  Blank.cover closedMatrixInput

theorem implementationLower
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.imp ltSentence I.reflection) :=
  H6.Pieces.implementationLower closedCover inst dist subst unions powers sep repl high

#check primitiveStep
#check closedMatrixReads
#check closedMatrixInput
#check closedCover
#check implementationLower
#print axioms primitiveStep
#print axioms closedMatrixReads
#print axioms closedMatrixInput
#print axioms closedCover
#print axioms implementationLower
end LTF.SUPPLY.Output
