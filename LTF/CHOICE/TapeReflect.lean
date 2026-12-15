import LTF.CHOICE.TapeMono

/-! Reflection is contravariant in the accepted proof certificates.
Both the closed instance and its translation keep the original witnesses. -/
namespace LTF.CHOICE.Tape
open LaverReflection
open LTF.A.Model (Ops sat sat_and sat_ex ext)
open Laver.Arith (Form PA)
open LTF.A.Model (IsPA completeness)
open LTF.I.Direct (Parts independent)

def substituteProof (p : Parts) (q : Form 5) : Parts := {p with proof := q}

theorem reverseParts (p : Parts) (q : Form 5)
    (h : ∀ {M : Type} [Ops M] [IsPA M] (ρ : Fin 5 → M), sat ρ p.proof → sat ρ q) :
    PA (.imp (substituteProof p q).sentence p.sentence) := by
  apply completeness
  intro M ops pa
  simp only [Parts.sentence,substituteProof,sat,sat_and,sat_ex]
  intro reflect b a d
  rintro ⟨shape,u,v,inst,tr,prf⟩
  exact reflect b a d ⟨shape,u,v,inst,tr,h _ prf⟩

theorem reverseIndependent (q : Form 5)
    (h : ∀ {M : Type} [Ops M] [IsPA M] (ρ : Fin 5 → M),
      sat ρ (prfTE (slot 2) (slot 4) 5) → sat ρ q) :
    PA (.imp (substituteProof independent q).sentence RFN) := by
  rw [← I.Direct.right_sentence]
  exact reverseParts independent q h

#print axioms reverseIndependent
end LTF.CHOICE.Tape
