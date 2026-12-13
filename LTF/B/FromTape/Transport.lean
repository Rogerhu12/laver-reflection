import LTF.B.FromTape.Paired
import LTF.B.FromTape.Recode

/-! The operational comparison and the exact five-slot sequent. -/
namespace LTF.B.FromTape
open LTF.A.Model
open LTF.I.Direct
open Laver.Arith (Form Proof)
open Witness (Env initial Openings)
open Syntax (Formed)
variable {M : Type} [Ops M]

/-- The zeroth environment has no open arithmetic variables. A new
environment is needed only at a positive prefix, on the two shorter
outputs in the immediately preceding induction hypothesis. -/
structure Alignment (E : M → Prop) : Prop where
  rows : Witness.Paired.Rules E
  start : ∀ f v, Formed f → Formed v → Env E (num 0) f v initial f v
  step : ∀ B c l, Translate.Checked B c l → Openings E B c l

variable [IsPA M]

theorem transport {E : M → Prop} (cert : Alignment E)
    {u f : M} (trace : Translate.Full u f) (wf : Formed f) :
    ∃ v, Formed v ∧ Ordinary u v ∧ Link f v := by
  obtain ⟨_,B,l,c,_,_,_,⟨i,hi,_,last⟩,ok⟩ := trace
  exact Witness.block ok cert.rows.defn cert.start (Witness.Paired.matrices cert.rows ok)
    (cert.step B c l ok) ⟨i,hi,last⟩ wf

def Alignments : Prop :=
  ∀ (D : Type) [Ops D] [IsPA D], ∃ E : D → Prop, Alignment E

def EmbeddingStep : Prop :=
  ∀ (D : Type) [Ops D] [IsPA D],
    Implies (num embedding.body.code : D) Source.embeddingCode

theorem fromOrdinary (body : EmbeddingStep) (align : Alignments) :
    Proof [] (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,sat,marked_iff]
  intro outside
  rw [sat,Translate.translate_iff]
  intro tr
  rw [sat]
  intro checked
  obtain ⟨E,cert⟩ := align D
  obtain ⟨v,wf,t,link⟩ := transport cert tr (sourceFormed ρ checked)
  obtain ⟨p,hp,hq,_⟩ := retain (body D) ρ checked
  exact matching hq outside t (WellFormed.fromForm wf) (link p hp)

/-- Use the actual B generator on recognized inputs. The non-period
proof is a single PA sequent at free variables q,u,d,a,b. -/
theorem of_ordinary (input : UpperInput)
    (other : Proof [] (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result)))) :
    Recode independent implementation := by
  unfold Recode
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro _
  rw [sat]
  intro _
  rw [sat]
  intro tr
  rw [sat]
  intro pr
  change sat ρ result
  by_cases h : Marked (ρ 1)
  · exact fixed_intro input ρ h
  · have f := sound other ρ
    rw [sat,sat,marked_iff] at f
    exact f h tr pr

theorem recodeOfAlignment (input : UpperInput) (body : EmbeddingStep) (align : Alignments) :
    Recode independent implementation :=
  of_ordinary input (fromOrdinary body align)

#check Source.proof_iff
#check Translate.translate_iff
#check fromOrdinary
#check recodeOfAlignment
#print axioms Source.proof_iff
#print axioms Translate.translate_iff
#print axioms fromOrdinary
#print axioms recodeOfAlignment
end LTF.B.FromTape
