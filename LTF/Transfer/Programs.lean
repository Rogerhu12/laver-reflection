import LTF.Transfer.Forward
import LTF.GROWTH.Unpacked

/-! The two presentations of program totality can be used directly.
Neither requires a change of proof predicate inside PA. -/
namespace LTF.Transfer
open Laver.Arith (PA)
open LTF.GROWTH (DoubleWitness SmallTrial FiniteWitness)
open LTF.GROWTH.Machine (verifier)
open LTF.GROWTH

theorem packedProgram (w : FiniteWitness) (s : SmallTrial) :
    PA Machine.programBound :=
  transportBound (Record.claim verifier) (Record.pureRecords verifier w s)

theorem originalProgram (w : DoubleWitness) (s : SmallTrial) :
    PA (Unpacked.Bound verifier HUGE.prfHuge) :=
  transportBound (Unpacked.claim verifier) (Unpacked.pure verifier Unpacked.machineBelow w s)

#check (originalProgram : DoubleWitness → SmallTrial →
  PA (Unpacked.Bound verifier HUGE.prfHuge))
#print axioms packedProgram
#print axioms originalProgram
end LTF.Transfer
