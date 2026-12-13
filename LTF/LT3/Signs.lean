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
  exact ⟨σ 0,(signAt ..).mp u,(signAt ..).mp v⟩

theorem noHolds (σ : Fin 10 → M) (d : M) (eq : σ 0 = packed d)
    (h : sat σ (holds world (slot 9) 10)) : False := by
  apply noPositive noneHere (ext (num 0) σ) d eq
  apply h (num 0)
  intro j x _
  change sat _ (Endpoint.Signs.unary ambient (Endpoint.Raw.well Endpoint.edge) (slot 12) 13)
  rw [Endpoint.Signs.unary,sat_sub]
  let τ := ext x (ext j (ext (num 0) σ))
  let τ₀ := fun i : Fin 8 => val τ (ambient i 13)
  have e : (fun i => val τ (Fin.cases (slot 12 13) (fun u => ambient u 13) i)) =
      ext x τ₀ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [e]
  exact upper _ _

end LTF.LT3.Mask
