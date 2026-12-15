import LTF.IMPORT.Assembly
import LTF.TRACE.Upper

/-! The fixed branch uses the same checked upper input as TRACE and PERIOD. -/
namespace LTF.IMPORT
open Laver.Arith (PA ltSentence)
open LTF.I.Direct (Recode independent implementation)

theorem recode : Recode independent implementation :=
  recodeWithInput TRACE.input

theorem reflectionImp :
    PA (.imp I.reflection LaverReflection.RFN) :=
  B.FromTape.reflectionImp TRACE.input

theorem lower (implementationLower : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  A.Period.lower implementationLower recode

#check (recode : Recode independent implementation)
#check reflectionImp
#check lower
#print axioms recode
#print axioms reflectionImp
#print axioms lower
end LTF.IMPORT
