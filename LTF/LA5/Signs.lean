import LTF.LA5.Atoms
import LTF.LA5.Logic
import LTF.LA5.Quantifiers

/-! Eliminate the dependence of a sparse sign diagram on the bottom
frame. The two masks, the assignment codes and every challenge remain
internal to the given PA model. -/
namespace LTF.LA5
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 180000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

open SignRules

private theorem truthAux (ρ : Fin 8 → M) {w : Signs.World} (hw : Flat (M := M) w) :
    sat ρ (Signs.positive w (slot 6) (slot 7) 8) ↔
      Positive (ρ 1) (ρ 0) := by
  change Check ρ (Signs.positive w (slot 6) (slot 7)) ↔ _
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt,atomic8 hw,connectives8,binder8 hw]
  <;> rfl

private theorem residualAux (ρ : Fin 13 → M) {w : Signs.World} (hw : Flat (M := M) w) :
    sat ρ (Signs.positive w (slot 10) (slot 12) 13) ↔
      Positive (ρ 2) (ρ 0) := by
  change Check ρ (Signs.positive w (slot 10) (slot 12)) ↔ _
  simp only [Signs.positive,allAt,existAt,yes,arrow,hitAt,atomic13 hw,connectives13,binder13 hw]
  <;> rfl

theorem atTruth (ρ : Fin 8 → M) (u i : T) :
    sat ρ (Signs.positive (Signs.bottom u i) (slot 6) (slot 7) 8) ↔
      Positive (ρ 1) (ρ 0) := truthAux ρ (fixedFlat u i)

theorem atResidual (ρ : Fin 13 → M) (u i : T) :
    sat ρ (Signs.positive (Signs.bottom u i) (slot 10) (slot 12) 13) ↔
      Positive (ρ 2) (ρ 0) := residualAux ρ (fixedFlat u i)

theorem fromTruth (ρ : Fin 7 → M) (h : sat ρ Signs.truth) (v : M) :
    Positive (ρ 0) v :=
  (atTruth (ext v ρ) (slot 4) (slot 3)).mp
    (h v (assigned (ext v ρ) (slot 4) (slot 3) (slot 7)))

end LTF.LA5
