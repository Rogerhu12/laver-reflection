import LTF.LA5.Record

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

theorem emptyEdge (ρ : Fin 8 → M) (x : M) :
    ¬sat (ext x (ext rootName ρ)) edge := by
  intro h
  have hneg : ¬sat (ext x (ext rootName ρ)) q.record.lift :=
    fun u => noRecord ρ ((sat_lift ..).mp u)
  have out : sat (ext x (ext rootName ρ)) source.edge := ((sat_and ..).mp h).2 hneg
  rw [G.UnitPA.Data.edge,sat,sat,source.apply_args] at out
  have notNum : ¬sat (ext x (ext rootName ρ)) numeric := by
    intro hx
    obtain ⟨u,v,_,eq,uv⟩ := (numeric_spec ρ x rootName).mp hx
    have ev : num 0 = v := (pair_inj eq).2
    rw [← ev] at uv
    exact not_lt_zero _ uv
  obtain ⟨p,hp,_⟩ := (source.range_spec ρ x rootName).mp
    (source.answer_domain ρ _ _ _ _ (out notNum))
  obtain ⟨t,_,eq⟩ := (positive_spec ρ p rootName).mp hp
  have pos := pair_pos p t
  rw [← (pair_inj eq).1] at pos
  exact lt_irrefl _ pos

end LTF.LA5
