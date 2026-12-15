import LTF.Transfer.Programs
import LTF.GROWTH.Domination
import LTF.GROWTH.Witness.Result
import LTF.GROWTH.Small.Complete

/-! Growth is a consequence of the forward transfer alone.
The reverse two-level collapse is not used by these theorems. -/
namespace LTF.Transfer
open Laver.Arith (PA)
open LaverReflection (prfTE)
open HUGE (prfHuge)
open GROWTH

theorem trialBounds : Growth := ⟨witness,small⟩

theorem pureWitness : PA (Bound prfTE) := pureGrowth trialBounds
theorem boundedWitness : PA (Bound prfHuge) := measureGrowth trialBounds
theorem packed : PA Machine.programBound := packedProgram witness small
theorem records : PA (Unpacked.Bound Machine.verifier prfHuge) :=
  originalProgram doubleWitness small
theorem totalProgram : PA (Program.domination prfHuge) :=
  Program.ofRecords records

#check (boundedWitness : PA (GROWTH.Bound HUGE.prfHuge))
#check (totalProgram : PA (GROWTH.Program.domination HUGE.prfHuge))
#print axioms trialBounds
#print axioms pureWitness
#print axioms boundedWitness
#print axioms packed
#print axioms records
#print axioms totalProgram
end LTF.Transfer
