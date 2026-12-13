import LTF.LA34.Query
import LTF.LA34.Interior
import LTF.LA34.Pairs

/-! In the fixed reading every nonempty bottom row contains the same empty
row. Consequently no row can contain a Kuratowski pair. This is specific
to the actual E and G readers used in Endpoint.Fixed. -/
namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
set_option maxRecDepth 4096
set_option maxHeartbeats 460000
variable {M : Type} [Ops M] [IsPA M]

private theorem interiorBot (ρ : Fin 8 → M) (y z : M)
    (h : sat (ext y (ext z ρ)) Signs.interior) :
    sat (ext (bot M) (ext z ρ)) Signs.interior := by
  rw [interiorAt] at h ⊢
  exact ⟨lowBot ρ y h.1,h.2.1,edgeBot ρ y z h.2.2⟩

private theorem interiorEmpty (ρ : Fin 8 → M) (y : M) :
    ¬ sat (ext y (ext (bot M) ρ)) Signs.interior :=
  fun h => botEmpty ρ y ((interiorAt ..).mp h).2.2


theorem oneWell (ρ : Fin 8 → M) : sat (ext (num 1) ρ) (Raw.well Signs.interior) :=
  botWell ρ _ (interiorEmpty ρ)

/-- No two labels have an internally witnessed bisimulation here.
This also rules out a positive membership atom, which needs such a witness. -/
theorem noSim (ρ : Fin 8 → M) (x y : M) :
    ¬ sat (ext x (ext y ρ)) (Raw.sim Signs.interior) := by
  intro h
  rw [Raw.sim, sat_ex] at h
  obtain ⟨z,hz⟩ := h
  exact noPairs ρ _ (interiorEmpty ρ) (interiorBot ρ) x y z ((sat_and ..).mp hz).2

#print axioms oneWell
#print axioms noSim
end LTF.LA34

