import LTF.UD1.AddOne
import LTF.UD1.IterLaws

/-! The exact B addition graph at the numeral one has already been
computed by the ZF proof of AddOne. Discharge its addition-law premise
using the closed, accepted UD1 proof, keeping both graph directions. -/
namespace LTF.EXPORT.Translation.Fixed.AddOne
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1.Arithmetic (nat one)

def comparison : Tree (all 140 (all 145
    (imp (nat 140) (imp one
      (iff (LTF.UD1.AddOne.add 140 145) (succAt 140 145)))))) :=
  LTF.UD1.AddOne.comparison.mp LTF.UD1.addition

def allNames : Tree (all 124 (all 140 (all 145
    (imp (nat 140) (imp one
      (iff (LTF.UD1.AddOne.add 140 145) (succAt 140 145))))))) :=
  Tree.generalize 124 comparison

def numeralExists : Tree (ex 124 one) := LTF.UD1.AddOne.oneExists

def numeralNatural : Tree (imp one (nat 124)) := LTF.UD1.AddOne.natural

def forward : Tree (imp one
    (imp (LTF.UD1.AddOne.add 140 142) (succAt 140 142))) :=
  LTF.UD1.AddOne.forward

#print axioms comparison
#print axioms allNames
end LTF.EXPORT.Translation.Fixed.AddOne
