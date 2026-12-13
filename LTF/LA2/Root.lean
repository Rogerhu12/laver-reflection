import LTF.LA2.Interior

/-! The positive sign at the visited root, for an arbitrary world. -/
namespace LTF.LA2
open Laver.Arith
open LTF.A.Model
open LTF.Endpoint
open LTF.Endpoint.Signs
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)
open LTF.B.HeadCheck (numCons)

set_option maxRecDepth 4096

variable {M : Type} [Ops M] [IsPA M] {n : Nat}

/-- Extract only the atomic root check before choosing the world. -/
theorem rootRule (σ : Fin 7 → M) (w : World) (u : M)
    (h : sat (ext u σ) (positive w (slot 6) (slot 7) 8)) :
    ∃ ρ : Fin 13 → M, ρ 0 = u ∧ ρ 1 = σ 0 ∧ mark (ρ 2) (ρ 1) (ρ 0) ∧
      sat ρ (atomic w (slot 10) (slot 11) (slot 12) 13) := by
  simp only [positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,Signs.hit,sat_ex,sat_and,sat,signAt] at h
  obtain ⟨p,s,seen,yes,check⟩ := h (num 0)
  let τ := ext s (ext p (ext (num 0) (ext u σ)))
  let ρ := ext u (ext (σ 0) τ)
  have cells := check (σ 0) u seen
  exact ⟨ρ,rfl,rfl,yes,cells.1⟩

#print axioms rootRule
end LTF.LA2
