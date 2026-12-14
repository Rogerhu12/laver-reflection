import LTF.EXPORT.Interface
import LTF.TRACE.Upper
import LTF.EXPORT.Outputs
import LTF.EXPORT.SchemeNumeralsBack
import LTF.EXPORT.TranslationWriter
import LTF.EXPORT.TranslationNames
import LTF.EXPORT.SchemeBodyNatural
import LTF.EXPORT.SchemeNumerals
import LTF.EXPORT.SchemeBodyCritical
import LTF.EXPORT.SchemeBodyAlpha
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
example {M : Type} [A.Model.Ops M] [A.Model.IsPA M] :
    Catalogue.GroundRows M := Ground.closedRows

#check Logical.zfAxioms
#check Ground.closedRows
#check Synchronized.generated
#check SchemeNumerals.numeralLink
#check SchemeBody.chainBack
#check Translation.instanceWritten
example {M : Type} [A.Model.Ops M] [A.Model.IsPA M] :
    B.Recode.SchemeRows M := Scheme.rows

#check Scheme.link
#check Scheme.rows
#print axioms Scheme.link
#print axioms Scheme.rows
#check outputs
#check uniformFrom
#print axioms Logical.zfAxioms
#print axioms Ground.closedRows
#print axioms Synchronized.generated
#print axioms SchemeNumerals.numeralLink
#print axioms SchemeBody.chainBack
#print axioms Translation.instanceWritten
#print axioms outputs
#print axioms uniformFrom
example : TRACE.input = PERIOD.joinedUpper TRACE.geometry :=
  TRACE.joinedInput
example : B.check .zf TRACE.input.tape (B.X.upper B.embedding B.sigmaHat) = true :=
  TRACE.checkedInput

example (translation : ∀ (M : Type) [A.Model.Ops M] [A.Model.IsPA M],
    FixedTranslation (M := M)) : A.Period.Uniform :=
  uniformFrom TRACE.input translation

end LTF.EXPORT.Audit
