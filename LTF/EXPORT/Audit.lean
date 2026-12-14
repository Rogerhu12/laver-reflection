import LTF.EXPORT.Assembly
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


/-! The completed consumer tests have no writer, bridge or recoding
hypothesis. In particular, the original two-slot PA writer is retained. -/
example : A.Period.Uniform := LTF.EXPORT.uniform
example : PA (.all (.all A.Period.writer)) := LTF.EXPORT.uniform
example : A.Period.Tape TRACE.input := LTF.EXPORT.tape
example : PA (.imp LaverReflection.RFN LaverReflection.LT) := LTF.EXPORT.upper
example : OutputConstruction := LTF.EXPORT.outputConstruction

example {M : Type} [A.Model.Ops M] [A.Model.IsPA M] :
    Translation.FixedBodyBridge (M := M) := LTF.EXPORT.fixedBodyBridge

example {M : Type} [A.Model.Ops M] [A.Model.IsPA M] :
    FixedTranslation (M := M) := LTF.EXPORT.fixedTranslation

open A.Model in
example {M : Type} [Ops M] [IsPA M] (k u : M)
    (h : sat (ext u (ext k Fin.elim0))
      (A.Outer.instanceGraph A.Outer.fixed (A.Outer.single (.var 1)) (.var 0))) :
    ∃ e v, sat (outputEnv k u e v) I.Direct.independent.translate ∧
      sat (outputEnv k u e v) I.Direct.independent.proof :=
  LTF.EXPORT.checkedOutput k u h

open A.Model in
example {M : Type} [Ops M] (k u e v : M) :
    outputEnv k u e v 0 = v ∧ outputEnv k u e v 1 = u ∧
      outputEnv k u e v 2 = e ∧ outputEnv k u e v 3 = pair k (num 0) ∧
      outputEnv k u e v 4 = val Fin.elim0 (A.Outer.fixed : Laver.Arith.Term 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#check LTF.EXPORT.fixedBodyChecked
#check LTF.EXPORT.fixedBodyBridge
#check LTF.EXPORT.fixedTranslation
#check LTF.EXPORT.outputConstruction
#check LTF.EXPORT.checkedOutput
#check LTF.EXPORT.uniform
#check LTF.EXPORT.tape
#check LTF.EXPORT.upper
#print axioms LTF.EXPORT.fixedBodyChecked
#print axioms LTF.EXPORT.fixedBodyBridge
#print axioms LTF.EXPORT.fixedTranslation
#print axioms LTF.EXPORT.outputConstruction
#print axioms LTF.EXPORT.checkedOutput
#print axioms LTF.EXPORT.uniform
#print axioms LTF.EXPORT.tape
#print axioms LTF.EXPORT.upper

/-! Exact syntax-side consumers used by the unchanged fixed comparison. -/
#check Shared.ValueBounds.formalBound
#check Shared.NodeReady.ofRoom
#check Shared.GuardNames.forward
#check Shared.GuardNames.backward
#print axioms Shared.ValueBounds.formalBound
#print axioms Shared.NodeReady.ofRoom
#print axioms Shared.GuardNames.forward
#print axioms Shared.GuardNames.backward
#print axioms Shared.Fixed.comparison

end LTF.EXPORT.Audit
