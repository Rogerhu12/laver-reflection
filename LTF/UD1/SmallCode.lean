import LTF.UD1.CodeSize

/-! D10. Conversion from the four fixed graphs to the temporary names
of the actual atom. Each conversion is a pure Hilbert derivation. -/
namespace LTF.UD1.Small
open LTF.C.Hilbert LTF.C.Hilbert.Readout
open LTF.U1 LTF.U1.Arithmetic

def levelChange : Rule fixedPower levelTarget :=
  Alpha.sound 300 _ _ (by decide +kernel)
def addChange : Rule fixedAdd addTarget :=
  Alpha.sound 300 _ _ (by decide +kernel)
def mulChange : Rule fixedMul mulTarget :=
  Alpha.sound 300 _ _ (by decide +kernel)
def limitChange : Rule fixedLimit limitTarget :=
  Alpha.sound 300 _ _ (by decide +kernel)

def smallCode : Rule packed Witness.smallCode :=
  fromConversions ⟨levelChange,addChange,mulChange,limitChange⟩

#print axioms smallCode
end LTF.UD1.Small
