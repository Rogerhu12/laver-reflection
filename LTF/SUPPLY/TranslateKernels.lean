import LTF.SUPPLY.TranslateSignedTerms
import LTF.SUPPLY.ArithmeticWitness

/-! The three signed arithmetic kernels are actual internal graphs.
This closes the term reading without external arithmetic assumptions. -/
namespace LTF.SUPPLY.TranslateSignedTerms
open LTF.A.Model LTF.H6
open LTF.I.Translate LTF.I.Translate.PAInd
variable {M : Type} [Ops M] [IsPA M]

def arithmeticKernels : Kernels M where
  plus := fun _ _ _ _ _ _ adm hx hy hz ex ey =>
    ⟨TranslateArithmetic.positiveAddition adm hx hy hz ex ey,
      ArithmeticWitness.negativeAddition adm hx hy hz ex ey⟩
  times := fun _ _ _ _ _ _ adm hx hy hz ex ey =>
    ⟨TranslateArithmetic.positiveMultiplication adm hx hy hz ex ey,
      ArithmeticWitness.negativeMultiplication adm hx hy hz ex ey⟩
  power := fun _ _ _ _ _ _ adm hx hy hz ex ey =>
    ⟨TranslateArithmetic.positiveExponentiation adm hx hy hz ex ey,
      ArithmeticWitness.negativeExponentiation adm hx hy hz ex ey⟩

theorem sound {c d j z p : M} (h : Derived program (termRow c d j z p)) :
    TermSound c d j z p := termSound arithmeticKernels h

#print axioms arithmeticKernels
#print axioms sound
end LTF.SUPPLY.TranslateSignedTerms
