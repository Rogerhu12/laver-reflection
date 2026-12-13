import LTF.H6.Choice

/-!
# Splitting a visited sign mask

Only visited bits can contribute. The selection predicate may be
arbitrary arithmetic data on formula codes. Both resulting masks
retain exactly the selected signed visits, also at nonstandard indices.
-/
namespace LTF.H6.Choice
open LTF.A.Model
open Diagonal (atom)
variable {M : Type} [Ops M] [IsPA M]

def Trimmed (C : M → Prop) (p s yes no : M) :=
  (∀ c e, mark yes c e ↔ C c ∧ mark p c e ∧ mark s c e) ∧
  (∀ c e, mark no c e ↔ C c ∧ mark p c e ∧ ¬ mark s c e)

private theorem retain {C Q : M → Prop} (d : Definable C) (dq : Definable Q) (p : M) :
    ∃ u, ∀ c e, mark u c e ↔ C c ∧ mark p c e ∧ Q (pair c e) := by
  let P := fun z => bit p z ∧ Q z ∧ ∃ c e, z = pair c e ∧ C c
  have dp : Definable P := by
    unfold P bit pair S
    definable
  obtain ⟨u,get,_⟩ := Names.code_of dp p (fun _ h => Names.bit_lt h.1)
  refine ⟨u,fun c e => ?_⟩
  constructor
  · intro hu
    obtain ⟨hp,hq,a,b,eq,hc⟩ := (get (pair c e)).mp hu
    exact ⟨(pair_inj eq).1.symm ▸ hc,hp,hq⟩
  · rintro ⟨hc,hp,hq⟩
    exact (get _).mpr ⟨hp,hq,c,e,rfl,hc⟩

theorem trim {C : M → Prop} (d : Definable C) (p s : M) :
    ∃ yes no, Trimmed C p s yes no := by
  have pos : Definable (bit s) := by
    unfold Definable bit pair S
    definable
  have neg : Definable (fun z => ¬ bit s z) := dp_not pos
  obtain ⟨yes,hy⟩ := retain d pos p
  obtain ⟨no,hn⟩ := retain d neg p
  exact ⟨yes,no,hy,hn⟩

end LTF.H6.Choice
