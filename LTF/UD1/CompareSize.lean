import LTF.UD1.Large

/-! The two changes of the temporary graph names in the actual size atom. -/
namespace LTF.UD1.Powers
open LTF.C.Hilbert LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

def leftConversion : Rule (smallPower 3) (power 5 6 3) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def rightConversion : Rule (smallPower 4) (power 5 6 4) :=
  Alpha.sound 300 _ _ (by decide +kernel)

def large (p : Tree powLaw) : Rule sized Witness.large :=
  fromConversions p leftConversion rightConversion

#print axioms large
end LTF.UD1.Powers
