import LTF.G.UnitCells
import LTF.G.UnitRaw

/-!
# A fresh positive label at the selected PA marker

The six appended fields and the first field all carry the same
internal marker. The last coordinate is therefore exactly on the
excluded boundary of the old copy. The history payload can vary
freely. The positive-cell range is still exactly the old copy.

Positive means the arithmetic positive-label formula of UnitPA.
No command or history qualification is asserted for the new label.
-/
namespace LTF.TOP2.TagFresh
open Laver.Arith LTF.A.Model
open LTF.G.UnitPA (first positive positive_spec positive_unique unique_first)
open LTF.G.UnitPA.Coded (data path q positive_below)
variable {M : Type} [Ops M]

def tail (p : M) := A.Model.pack (fun _ : Fin 6 => p)

variable [IsPA M]

theorem cellPositive (p : M) : lt (num 0) (pair p (tail p)) :=
  pair_pos _ _

theorem last (p : M) : Gets (pair p (tail p)) (num 6) p :=
  gets_pack (fun _ : Fin 7 => p) 6

omit [IsPA M] in
theorem marker (ρ : Fin 8 → M) (p payload : M) :
    sat (ext p (ext (pair (pair p (tail p)) payload) ρ)) positive :=
  (positive_spec ρ p _).mpr ⟨tail p,payload,rfl⟩

/-- This also applies to a separately supplied seven-entry cell. -/
theorem oldAt (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (p : M)
    (hp : sat (ext p ρ) (first path)) (c : Fin 7 → M) (payload : M) :
    sat (ext (pair (A.Model.pack c) payload) ρ) (data f o).old ↔ lt (c 6) p := by
  let z := pair (A.Model.pack c) payload
  have read : sat (ext z (ext p ρ)) (data f o).below ↔ lt (c 6) p :=
    positive_below (ext z (ext p ρ)) (.var 0) (.var 1) c payload rfl
  rw [(data f o).old_spec]
  constructor
  · rintro ⟨u,hu,b⟩
    have e := unique_first path ρ p u hp hu
    subst u
    exact read.mp b
  · exact fun h => ⟨p,hp,read.mpr h⟩

theorem fresh (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (p payload : M)
    (hp : sat (ext p ρ) (first path)) :
    ¬ sat (ext (pair (pair p (tail p)) payload) ρ) (data f o).old :=
  fun h => lt_irrefl p ((oldAt f o ρ p hp (fun _ => p) payload).mp h)

theorem range (f : Form 10) (o : Form 13) (ρ : Fin 8 → M) (p payload y : M)
    (hp : sat (ext p ρ) (first path)) :
    sat (ext y (ext (pair (pair p (tail p)) payload) ρ)) (data f o).range ↔
      sat (ext y ρ) (data f o).old := by
  let z := pair (pair p (tail p)) payload
  have tag := marker ρ p payload
  rw [(data f o).range_spec,(data f o).old_spec]
  constructor
  · rintro ⟨u,hu,b⟩
    have e := positive_unique ρ p u z tag hu
    subst u
    exact ⟨p,hp,b⟩
  · rintro ⟨u,hu,b⟩
    have e := unique_first path ρ p u hp hu
    subst u
    exact ⟨p,tag,b⟩

/-- The selected query law gives one marker for every payload and
all range arguments at that same eight-slot environment. -/
theorem available (f : Form 10) (o : Form 13) (ρ : Fin 8 → M)
    (law : sat ρ (q f o).law) :
    ∃ p, sat (ext p ρ) (first path) ∧ lt (num 0) (pair p (tail p)) ∧
      ∀ payload, ¬ sat (ext (pair (pair p (tail p)) payload) ρ) (data f o).old ∧
        ∀ y, sat (ext y (ext (pair (pair p (tail p)) payload) ρ)) (data f o).range ↔
          sat (ext y ρ) (data f o).old := by
  obtain ⟨z,hz,_⟩ := (data f o).same_record ρ law
  obtain ⟨_,p,hp,_⟩ := ((data f o).record_spec ρ z).mp hz
  exact ⟨p,hp,cellPositive p,fun payload =>
    ⟨fresh f o ρ p payload hp,fun y => range f o ρ p payload y hp⟩⟩

#print axioms cellPositive
#print axioms last
#print axioms oldAt
#print axioms fresh
#print axioms range
#print axioms available
end LTF.TOP2.TagFresh
