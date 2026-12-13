import LTF.LA34.Rows

/-! Isolate the two cut tests and the raw relation, with the
same eight parameters at each occurrence. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (cellBelow number_below truthTag reading visit tests parameters sat_read)
open LTF.D.Internal.Supply (hide)
open LTF.F.Internal (skip)
open Coordinates (digitAt visitTestAt orbitAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 460000
variable {M : Type} [Ops M]

variable [IsPA M]

open LaverReflection (slot)
def low (ρ : Fin 8 → M) (y : M) :=
  sat (ext y (ext (num 0) ρ)) (Signs.below (slot 4) (slot 6) (slot 9) 10)

theorem interiorAt (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) Signs.interior ↔
    low ρ y ∧ low ρ z ∧ sat (ext y (ext z ρ)) edge := by
  simp only [Signs.interior, LaverReflection.both, sat_and, Signs.binary, sat_sub]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
      Signs.get, cellBelow, sat_ex, sat_and, sat_read, orbitAt, sat, val_lift] <;> rfl
  · simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
      Signs.get, cellBelow, sat_ex, sat_and, sat_read, orbitAt, sat, val_lift] <;> rfl
  · apply Iff.of_eq
    apply congrArg (fun σ => sat σ edge)
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩
    | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ => rfl
    | ⟨k+10,h⟩ => omega

theorem lowBot (ρ : Fin 8 → M) (y : M) (h : low ρ y) : low ρ (bot M) := by
  simp only [low, Signs.below, LaverReflection.someF, LaverReflection.both,
    Signs.get, sat_read, sat_ex, sat_and, orbitAt] at h ⊢
  obtain ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,_⟩ := h
  refine ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,?_⟩
  exact number_below _ _ _ (num 0) rfl

end LTF.LA34
