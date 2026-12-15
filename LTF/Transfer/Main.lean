import LTF.Transfer.Equivalence
import LTF.Transfer.Growth
import LTF.Transfer.Check

/-! Arithmetic equivalence, reflection and growth for the positive
finite huge-cardinal scheme. Each conjunct is a closed PA formula.
In particular neither LT nor any soundness hypothesis is assumed
by the derivation. -/
namespace LTF.Transfer
open Laver.Arith (Form PA)
open LaverReflection (prfTE)
open LTF.A.Model
open HUGE (prfHuge RFNHuge)

theorem completed : Remaining := ⟨conversions,trialBounds⟩

def conclusion : Form 0 :=
  .and (EquivAr prfHuge prfTE)
    (.and (.iff LaverReflection.LT RFNHuge)
      (.and (GROWTH.Bound prfHuge) (GROWTH.Program.domination prfHuge)))

theorem main : PA conclusion := by
  obtain ⟨a,r,w⟩ := assemble completed
  apply completeness
  intro M _ _
  exact (sat_and ..).mpr ⟨sound a Fin.elim0,(sat_and ..).mpr
    ⟨sound r Fin.elim0,(sat_and ..).mpr ⟨sound w Fin.elim0,sound totalProgram Fin.elim0⟩⟩⟩

/-- All four formulas in the separately written statement, with the actual
register-machine verifier in its prescribed four slots. -/
theorem checked : PA (Statement.goal GROWTH.Machine.verifier) := by
  rw [Statement.goal,Statement.proofs,Statement.reflective,
    Statement.matrix,Statement.computation]
  exact main

#check (main : PA
  (.and (EquivAr HUGE.prfHuge LaverReflection.prfTE)
    (.and (.iff LaverReflection.LT (reflection HUGE.prfHuge))
      (.and (GROWTH.Bound HUGE.prfHuge) (GROWTH.Program.domination HUGE.prfHuge)))))
#print axioms completed
#print axioms main
#check (checked : PA (Statement.goal GROWTH.Machine.verifier))
#print axioms checked
end LTF.Transfer
