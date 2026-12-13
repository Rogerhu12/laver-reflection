import LTF.LA5.Guard
import LTF.LA5.Lower
import LTF.LA5.Empty

namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.D.Internal.Supply (hide)
open LTF.G.UnitPA (numeric numeric_spec positive_spec)
open LTF.G.UnitPA.Coded (number_below truthTag reading visit cellBelow orbit sat_read)
open LaverReflection (slot someF both)

set_option maxRecDepth 8192
set_option maxHeartbeats 220000

variable {M : Type} [Ops M]

variable [IsPA M]

private theorem rootEdge (ρ : Fin 8 → M) (x z : M)
    (h : sat (ext x (ext z ρ)) edge) : sat (ext rootName (ext z ρ)) edge := by
  simp only [edge,sat_and,sat,sat_lift] at h ⊢
  refine ⟨fun recEq => ?_,fun neg => outsideRoot ρ x z neg (h.2 neg)⟩
  have k := h.1 recEq
  rw [cut,sat_ex] at k ⊢
  obtain ⟨⟨b,hb⟩,foundAt⟩ := k
  rw [sat_and,I.sat_skip] at hb
  refine ⟨⟨b,(sat_and ..).mpr ⟨(I.sat_skip ..).mpr hb.1,?_⟩⟩,foundAt⟩
  rw [sat_sub,sat_sub]
  exact number_below _ (.var 0) (.var 1) (num 0) rfl

theorem rooted (ρ : Fin 8 → M) (x y : M) :
    sat (ext x (ext y ρ)) Signs.interior →
      sat (ext rootName (ext y ρ)) Signs.interior := by
  simp only [Signs.interior,both,sat_and]
  rintro ⟨hx,hy,h⟩
  exact ⟨lowerRoot ρ x y 9 (.inl rfl) hx,lowerRoot ρ x y 8 (.inr rfl) hy,
    (edgeAt ρ rootName y).mpr (rootEdge ρ x y ((edgeAt ρ x y).mp h))⟩

theorem emptyRoot (ρ : Fin 8 → M) (x : M) :
    ¬ sat (ext x (ext rootName ρ)) Signs.interior := by
  simp only [Signs.interior,both,sat_and]
  rintro ⟨_,_,h⟩
  exact emptyEdge ρ x ((edgeAt ρ x rootName).mp h)

end LTF.LA5
