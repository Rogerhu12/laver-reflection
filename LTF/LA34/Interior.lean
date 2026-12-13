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
private def Small (y p : M) : Prop :=
  ∃ a b, y = pair a b ∧ (a ≠ num 0 → ∃ t, Gets a (num 6) t ∧ lt t p)

private theorem smallAt {n : Nat} (σ : Fin n → M) (y p : Term n) :
    sat σ (cellBelow y p) ↔ Small (val σ y) (val σ p) := by
  simp only [cellBelow,sat_ex,sat_and,sat,sat_read,val_lift]
  <;> rfl

private def LowAt (u h y : M) : Prop :=
  ∃ s t p l x z, Gets u (num 0) s ∧ Gets u (num 2) t ∧ Gets u (num 4) p ∧
    Gets u (num 6) l ∧ Gets l (num 0) x ∧ Coordinates.Path s t p h x z ∧ Small y z

def low (ρ : Fin 8 → M) (y : M) := LowAt (ρ 3) (ρ 1) y

private theorem belowAt (σ : Fin 10 → M) (y : LaverReflection.T) (i : Fin 10)
    (ey : y 16 = .var (param 6 i)) :
    sat σ (Signs.below (slot 4) (slot 6) y 10) ↔ LowAt (σ 5) (σ 3) (σ i) := by
  simp only [Signs.below,LaverReflection.someF,LaverReflection.both,Signs.get,
    sat_ex,sat_and,sat_read,orbitAt,smallAt,Nat.reduceAdd,ey,LowAt]
  <;> rfl

theorem interiorAt (ρ : Fin 8 → M) (y z : M) :
    sat (ext y (ext z ρ)) Signs.interior ↔
    low ρ y ∧ low ρ z ∧ sat (ext y (ext z ρ)) edge := by
  simp only [Signs.interior, LaverReflection.both, sat_and, Signs.binary, sat_sub]
  refine and_congr (belowAt _ (slot 9) 0 rfl) (and_congr (belowAt _ (slot 8) 1 rfl) ?_)
  apply Iff.of_eq
  apply congrArg (fun σ => sat σ edge)
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩
  | ⟨6,_⟩ | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ => rfl
  | ⟨k+10,h⟩ => omega

omit [IsPA M] in
theorem lowBot (ρ : Fin 8 → M) (y : M) (h : low ρ y) : low ρ (bot M) := by
  obtain ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,_⟩ := h
  exact ⟨s,t,p,l,x,z,h1,h2,h3,h4,h5,o,num 0,num 0,rfl,fun ne => (ne rfl).elim⟩

end LTF.LA34
