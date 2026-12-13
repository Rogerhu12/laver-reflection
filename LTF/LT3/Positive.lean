import LTF.LT3.Connectives

namespace LTF.LT3.Mask
open Laver.Arith LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (slot no both arr iffF)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
variable {M : Type} [Ops M] [IsPA M]

theorem noPositive {w : World} (none : NoMember M w) (σ : Fin 11 → M) (d : M)
    (eq : σ 1 = packed d) (h : sat σ (positive w (slot 9) (slot 10) 11)) : False := by
  obtain ⟨p,hp⟩ := (sat_ex ..).mp (h (num 0))
  obtain ⟨s,hs⟩ := (sat_ex ..).mp hp
  obtain ⟨u,q⟩ := (sat_and ..).mp hs
  obtain ⟨v,a⟩ := (sat_and ..).mp q
  have L : Local w σ (num 0) p s := by
    intro c e hc
    have active : sat (frame σ (num 0) p s c e) (hit (slot 12) (slot 14) (slot 15) 16) := by
      simp only [hit, signAt]
      exact hc
    obtain ⟨aa,z⟩ := (sat_and ..).mp (a c e active)
    exact ⟨aa,(sat_and ..).mp z⟩
  apply (localRules none L).noPacked d
  rw [← eq]
  rw [hit,signAt] at u v
  exact ⟨σ 0,u,v⟩

/-- The default valuation suffices if the upper domain is total. -/
theorem noValid (w : World) (none : NoMember M w)
    (total : ∀ τ : Fin 13 → M, sat τ (w.dom (slot 12) 13))
    (σ : Fin 10 → M) (d : M) (eq : σ 0 = packed d)
    (h : sat σ (holds w (slot 9) 10)) : False := by
  have good : sat (ext (num 0) σ) (assignment w (slot 10) 11) :=
    fun _ _ _ => total _
  exact noPositive none (ext (num 0) σ) d eq (h (num 0) good)

end LTF.LT3.Mask
