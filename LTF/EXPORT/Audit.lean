import LTF.EXPORT.Interface
import LTF.EXPORT.Ground
import LTF.EXPORT.LogicalRows
import LTF.EXPORT.SchemeReader
import LTF.EXPORT.SchemeCodes
import LTF.EXPORT.TranslationTrace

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

example {M : Type} [A.Model.Ops M] [A.Model.IsPA M] :
    B.Recode.LogicalRows M := Logical.logicalRows

#check Catalogue.generated
#check Ground.compile
#check SchemeCode.equation
#check SchemeReader.numeralRows
#check Translation.written_iff
#print axioms Logical.logicalRows
#print axioms Ground.compile
#print axioms Catalogue.generated
#print axioms SchemeCode.equation
#print axioms SchemeReader.numeralRows
#print axioms Translation.written_iff
end LTF.EXPORT.Audit
