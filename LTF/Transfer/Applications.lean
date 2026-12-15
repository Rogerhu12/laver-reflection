import LTF.Transfer.MatrixInput
import LTF.Transfer.ProgramInput

/-! The original four conclusions together with their input guarantees.
The three translations exist before any proof is supplied. -/
namespace LTF.Transfer
open Laver.Arith (Form PA)
open LTF.A.Model

def applications : Form 0 :=
  .and (Statement.goal GROWTH.Machine.verifier)
    (.and Inputs.sentences
      (.and (Language.allMatrices 2 GROWTH.binds)
        (.and (Language.forProgram (GROWTH.Unpacked.code GROWTH.Machine.verifier)
                 GROWTH.bindsThree)
          (.and Inputs.matrices Inputs.programs))))

private theorem combine {p q : Form 0} (u : PA p) (v : PA q) : PA (.and p q) := by
  apply completeness
  intro M _ _
  exact (sat_and ..).mpr ⟨sound u Fin.elim0,sound v Fin.elim0⟩

theorem fromInputs : PA applications :=
  combine checked (combine Inputs.compareAll (combine Language.allTwo
    (combine Language.originalPA (combine Inputs.matrixBound Inputs.programBound))))

#check (fromInputs : PA applications)
#print axioms fromInputs
end LTF.Transfer
