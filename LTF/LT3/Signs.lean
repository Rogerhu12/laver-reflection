import LTF.LT3.Positive

namespace LTF.LT3.Mask
open Laver.Arith LTF.A.Model
open LTF.Endpoint.Signs
open LaverReflection (slot no both arr iffF)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
variable {M : Type} [Ops M] [IsPA M]

private theorem allLabels (σ : Fin 9 → M) : sat σ Endpoint.a.upper := by
  let ρ : Fin 8 → M := fun i => σ i.succ
  have eq : σ = ext (σ 0) ρ := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [eq]
  exact upper ρ _

private theorem total (τ : Fin 13 → M) : sat τ (world.dom (slot 12) 13) := by
  change sat τ (Endpoint.Signs.unary ambient (Endpoint.Raw.well Endpoint.edge) (slot 12) 13)
  rw [Endpoint.Signs.unary,sat_sub]
  exact allLabels _

theorem noHolds (σ : Fin 10 → M) (d : M) (eq : σ 0 = packed d)
    (h : sat σ (holds world (slot 9) 10)) : False :=
  noValid world noneHere total σ d eq h

end LTF.LT3.Mask
