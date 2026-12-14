import LTF.IMPORT.Closed

namespace LTF.IMPORT
open Laver.Arith (Proof PA ltSentence)
open LTF.I.Direct (Recode independent implementation)

-- These are the original five-slot predicate builders.
example :
    Proof [] (.imp (LaverReflection.translate (LaverReflection.slot 3) (LaverReflection.slot 4) 5)
      (.imp (LaverReflection.prfTE (LaverReflection.slot 2) (LaverReflection.slot 4) 5)
        (.ex (.ex (.and (A.Outer.bin I.Translate.ordinary (.var 3) (.var 0))
          (A.Outer.bin B.prfTE (.var 1) (.var 0))))))) :=
  B.FromTape.rawImport

example :
    Proof [] (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof B.FromTape.result))) :=
  B.FromTape.ordinaryProof

example (c : B.UpperInput) :
    Recode independent implementation := recodeWithInput c

example (c : B.UpperInput)
    (impl : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  lowerWithInput c impl

example : TRACE.input = PERIOD.joinedUpper TRACE.geometry :=
  TRACE.joinedInput

example :
    B.check .zf TRACE.input.tape (B.X.upper B.embedding B.sigmaHat) = true :=
  TRACE.checkedInput

example : B.uses TRACE.input.tape = [] :=
  TRACE.pureInput

-- The recognized branch uses this internal PA generator.
example :
    PA (.all (.ex (.ex (I.Scan.packet TRACE.input)))) :=
  B.generator_PA TRACE.input

example : Recode independent implementation := recode
example : PA (.imp I.reflection LaverReflection.RFN) := reflectionImp
example : B.FromTape.Period.OnPeriod := B.FromTape.Period.recode_iff.mp recode

example (impl : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  A.Period.lower impl recode

example (impl : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) := lower impl

-- The separate EXPORT obligation has to use this same input.
example (writer : A.Period.Tape TRACE.input) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  TRACE.independentUpper writer

#check B.FromTape.appendTranslation
#check B.FromTape.rawImport
#check B.FromTape.ordinaryProof
#check B.FromTape.Period.recode_iff
#check recode
#check reflectionImp
#check lower
#print axioms B.FromTape.rawImport
#print axioms B.FromTape.ordinaryProof
#print axioms B.FromTape.Period.recode_iff
#print axioms recode
#print axioms reflectionImp
#print axioms lower
end LTF.IMPORT
