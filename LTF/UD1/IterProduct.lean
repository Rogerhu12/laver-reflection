import LTF.UD1.MulOutput
import LTF.UD1.IterLaws

/-! The comparison and range check of arbitrary multiplication
graphs, now discharged from the constructed recursion laws. -/
namespace LTF.UD1.IterProduct
open LTF.C.Hilbert LTF.U1.Arithmetic

abbrev check := MulOutput.check
abbrev outputs := MulOutput.outputs

def total : Tree mulLaw := LTF.UD1.multiplication.mp LTF.UD1.addition
def derive := MulOutput.derive
def allOutputs : Tree outputs := derive.mp total

#print axioms allOutputs
end LTF.UD1.IterProduct
