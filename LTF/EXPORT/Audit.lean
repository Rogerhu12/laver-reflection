import LTF.EXPORT.Interface

namespace LTF.EXPORT.Audit
open Laver.Arith (PA Form)

example (out : OutputConstruction) : A.Period.Uniform := ofOutputs out
example (out : OutputConstruction) (c : B.UpperInput) : A.Period.Tape c :=
  tapeOfOutputs out c
example (out : OutputConstruction) (c : B.UpperInput) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) := upperOfOutputs out c

#check B.Recode.Built.out
#check B.Recode.numerals
#check B.Recode.numeralRowsPA
#check B.Recode.applyScheme
#print axioms B.Recode.Built.out
#print axioms B.Recode.numerals
#print axioms B.Recode.numeralRowsPA
#print axioms B.Recode.applyScheme
end LTF.EXPORT.Audit
