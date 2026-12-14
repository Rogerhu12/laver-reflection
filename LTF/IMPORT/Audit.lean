import LTF.IMPORT.Assembly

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
    (lower : PA (.imp ltSentence I.reflection)) :
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  lowerWithInput c lower

#check B.FromTape.appendTranslation
#check B.FromTape.rawImport
#check B.FromTape.ordinaryProof
#check B.FromTape.Period.recode_iff
#print axioms B.FromTape.rawImport
#print axioms B.FromTape.ordinaryProof
#print axioms B.FromTape.Period.recode_iff
end LTF.IMPORT
