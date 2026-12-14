import LTF.B.FromTape.WitnessAligned
import LTF.B.FromTape.WalkCompile
import LTF.H.ReadTruth
import LTF.H.Formation
import LTF.H.Substitution
import LTF.A.DirectBridge
import LTF.B.FromTape.ZeroFragment

/-! The embedding calculation is a closed ZF tape. It is independent
of the index on an incoming scheme line and of the upper period tape. -/
namespace LTF.B.FromTape
open LTF.I.Direct
open LTF.A.Model
open Laver.Arith (Proof)

theorem embeddingStep : EmbeddingStep := fun _ _ _ => Body.Witness.body

theorem fragment_PA :
    Proof [] (.imp ZeroFragment.fragment
      (.imp independent.translate (.imp independent.proof result))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro h
  obtain ⟨_,_,_,eq,_,_⟩ := (ZeroFragment.fragment_iff ρ).mp h
  have outside := unmarked_of_empty eq
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨v,t,cmp⟩ := ZeroFragment.transfer ρ h tr (sourceFormed ρ proof)
  obtain ⟨p,hp,hq,_⟩ := retain Body.Witness.body ρ proof
  exact matching hq outside t (WellFormed.fromForm cmp.1.2.1) (cmp.1.2.2 p hp)

theorem bottom_all_PA :
    Proof [] (.imp endsInBottom (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result)))) :=
  bottom_PA Body.Reify.whole_code Body.Witness.tape_check

/-- Append the change of conclusion to a verified replay. The old
conclusion and the implication remain available alongside the new
head. No branch test is necessary for this part of the construction. -/
theorem appendTranslation {M : Type} [Ops M] [IsPA M] (ρ : Fin 5 → M)
    (tr : sat ρ independent.translate) (proof : sat ρ independent.proof) :
    ∃ e v, Ordinary (ρ 1) v ∧ Accepted e v ∧ Scan.Valid e ∧
      Scan.Has e (ρ 0) ∧ Scan.Has e (Source.impS (ρ 0) v) ∧ Scan.Has e v := by
  obtain ⟨v,wf,t,link⟩ := Witness.Walk.compile
    ((Translate.translate_iff ρ).mp tr) (sourceFormed ρ proof)
  obtain ⟨p,hp,hq,_⟩ := retain Body.Witness.body ρ proof
  obtain ⟨r,hr,hi,keep⟩ := link p hp
  have old := keep _ hq
  obtain ⟨e,⟨he,hv,keep'⟩,pr⟩ := Scan.mp hr (WellFormed.fromForm wf) old hi
  exact ⟨e,v,t,pr,he,keep' _ old,keep' _ hi,hv⟩

/-- Ordinary Horn translation before the fixed-backend branch test.
Both source predicates here are the original five-slot builders. -/
theorem rawImport :
    Proof [] (.imp (LaverReflection.translate (LaverReflection.slot 3) (LaverReflection.slot 4) 5)
      (.imp (LaverReflection.prfTE (LaverReflection.slot 2) (LaverReflection.slot 4) 5)
        (.ex (.ex (.and (A.Outer.bin I.Translate.ordinary (.var 3) (.var 0))
          (A.Outer.bin B.prfTE (.var 1) (.var 0))))))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨e,v,t,pr,_⟩ := appendTranslation ρ tr proof
  rw [sat_ex]
  refine ⟨e,?_⟩
  rw [sat_ex]
  refine ⟨v,?_⟩
  rw [sat_and]
  let σ := ext v (ext e ρ)
  exact ⟨(binary σ I.Translate.ordinary (.var 3) (.var 0)).mpr t,
    (binary σ B.prfTE (.var 1) (.var 0)).mpr pr⟩

theorem ordinaryProof :
    Proof [] (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,sat,marked_iff]
  intro outside
  rw [sat]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨e,v,t,pr,_⟩ := appendTranslation ρ tr proof
  exact ordinary_intro (d := e) outside t pr

/-- The sole data argument is the same upper input used by H5. -/
theorem hc (input : UpperInput) : Recode independent implementation :=
  of_ordinary input ordinaryProof

theorem hcOfFrames (input : UpperInput) (build : Witness.Frames) :
    Recode independent implementation :=
  Witness.ofDescent input embeddingStep build

/-- Instantiate exactly the third argument of the consumer used by H5.
The reverse direction is the separate B3 task. -/
theorem compareTarget (input : UpperInput)
    (ic : Recode implementation independent) :
    I.target ↔ Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  I.Direct.target_iff H.formation H.substitution (hc input) H.readTruth
    A.Direct.formation A.Direct.substitution ic H.readTruthRev

theorem reflectionImp (input : UpperInput) :
    Laver.Arith.PA (.imp I.reflection LaverReflection.RFN) := by
  rw [← left_sentence, ← right_sentence]
  exact transfer independent implementation H.formation H.substitution (hc input) H.readTruth

#check Source.proof_iff
#check Translate.translate_iff
#check appendTranslation
#check rawImport
#print axioms appendTranslation
#print axioms rawImport
#check ordinaryProof
#print axioms ordinaryProof
#check reflectionImp
#print axioms reflectionImp
#check hcOfFrames
#print axioms hcOfFrames
#check compareTarget
#print axioms compareTarget
#check I.Direct.target_iff
#check hc
#check fragment_PA
#check bottom_all_PA
#print axioms fragment_PA
#print axioms bottom_all_PA
#print axioms hc
end LTF.B.FromTape
