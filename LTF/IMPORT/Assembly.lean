import LTF.B.FromTape.Recognized
import LTF.A.Period

/-! Import the original independent certificates on the same closed instance.
The input parameter below is the shared upper tape. The closed consumer is
obtained from the separately checked TRACE/PERIOD input. -/
namespace LTF.IMPORT
open Laver.Arith (PA ltSentence)
open LTF.I.Direct (Recode independent implementation)

theorem recodeWithInput (c : B.UpperInput) :
    Recode independent implementation :=
  B.FromTape.hc c

theorem lowerWithInput (c : B.UpperInput)
    (lower : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  A.Period.lower lower (recodeWithInput c)

#check recodeWithInput
#check lowerWithInput
#print axioms recodeWithInput
#print axioms lowerWithInput
end LTF.IMPORT
