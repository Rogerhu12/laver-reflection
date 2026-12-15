import LTF.B.FromTape.NaturalValue

/-! Definability of the strengthened value invariant on the same
six-field term rows. The first conjunct reuses the value comparison,
including formation and the two freshness conditions. -/
namespace LTF.B.FromTape.Witness.Walk
open LTF.A.Model
open Source (equal impS negS andS allS exS)
open Translate (high)
open Natural (localized)
open Fresh (Shift)
variable {M : Type} [Ops M] {d z j y f p : M}

def NaturalValues (n : M) :=
  Values n ∧ ∀ d z j y f p, n = H.pack 1 [d,z,j,y,f,p] →
    ∀ C s u, Run d f p C s u →
      ∀ t r w, lt C t → lt (num 7) t → lt (high y) t →
        Shift z t s r → Shift (high y) t u w → Under C r (localized t)

variable [IsPA M]

theorem naturalValues_def : Definable (NaturalValues (M := M)) := by
  let T := fun a : M => a = a
  have dt : Definable T := by unfold T; definable
  have de := defn dt
  have dv := values_def (M := M)
  have di := LTF.B.FromTape.derives_def (M := M)
  unfold Definable NaturalValues Under
  simp only [← env (T := T)]
  unfold Env localized exS andS equal allS impS negS high H.pack
  simp only [List.foldr]
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply app₄ Fresh.shiftFour
    | apply app₂ di
    | apply app₁ de
    | apply app₁ dv
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all

private theorem rowPair {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem naturalValues : NaturalValues (H.pack 1 [d,z,j,y,f,p]) ↔
    Paired.Room d z j y ∧ NaturalValue d z y f p := by
  constructor
  · rintro ⟨v,h⟩
    have g := values.mp v
    exact ⟨g.1,g.2,h d z j y f p rfl⟩
  · rintro ⟨room,v,h⟩
    refine ⟨values.mpr ⟨room,v⟩,?_⟩
    intro d' z' j' y' f' p' e
    simp [H.pack,rowPair] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    exact h

#check naturalValues_def
#print axioms naturalValues_def
#check naturalValues
#print axioms naturalValues
end LTF.B.FromTape.Witness.Walk
