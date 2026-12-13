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

theorem ordinaryProof :
    Proof [] (.imp (.neg (I.Translation.recognized (.var 1)))
      (.imp independent.translate (.imp independent.proof result))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat,sat,marked_iff]
  intro outside
  rw [sat,Translate.translate_iff]
  intro tr
  rw [sat]
  intro proof
  obtain ⟨v,wf,t,link⟩ := Witness.Walk.compile tr (sourceFormed ρ proof)
  obtain ⟨p,hp,hq,_⟩ := retain Body.Witness.body ρ proof
  exact matching hq outside t (WellFormed.fromForm wf) (link p hp)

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
