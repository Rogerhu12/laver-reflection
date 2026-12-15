import LTF.HUGE.Decode
import LTF.HUGE.Assembly
import LTF.GROWTH.Transfer

/-! The complete tape comparison follows from uniform proofs of the
individual scheme instances. Neither input assumes a general sentence
transfer, or an axiom universally quantified over all finite orders. -/
namespace LTF.HUGE
open LTF.A.Model
open Laver.Arith (PA)
open LTF.Transfer
open Rows

/-- Derive the given H(n) axiom inside the embedding scheme with choice.
Only a positive internal index can occur in this direction. -/
def EmbeddingsToMeasures : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], Replaces (measures : SchemeData M) embeddings

/-- Derive each E(m) using the higher H(m+2) instance in the target theory. -/
def MeasuresToEmbeddings : Prop :=
  ∀ (M : Type) [Ops M] [IsPA M], Replaces (embeddings : SchemeData M) measures

theorem compareSchemes (eh : EmbeddingsToMeasures) (he : MeasuresToEmbeddings) :
    Measures := by
  apply completeness
  intro A _ _
  rw [equiv_iff]
  intro s q _
  exact ⟨sameSentence decodes_H decodes_E (eh A) s q,
    sameSentence decodes_E decodes_H (he A) s q⟩

theorem comparePure (eh : EmbeddingsToMeasures) (he : MeasuresToEmbeddings)
    (ch : ChoiceRemoval) : PA (EquivAr prfHuge LaverReflection.prfTE) :=
  arithmeticOf (compareSchemes eh he) ch

theorem reflectHuge (eh : EmbeddingsToMeasures) (he : MeasuresToEmbeddings)
    (ch : ChoiceRemoval) : PA (.iff LaverReflection.LT RFNHuge) :=
  reflectionOf (compareSchemes eh he) ch

theorem growHuge (eh : EmbeddingsToMeasures) (he : MeasuresToEmbeddings)
    (ch : ChoiceRemoval) (pure : PA (GROWTH.Bound LaverReflection.prfTE)) :
    PA (GROWTH.Bound prfHuge) :=
  GROWTH.boundOf (compareSchemes eh he) ch pure

#print axioms compareSchemes
#print axioms comparePure
#print axioms reflectHuge
#print axioms growHuge
end LTF.HUGE
