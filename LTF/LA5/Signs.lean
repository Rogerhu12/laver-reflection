import LTF.LA5.Positive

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
set_option maxHeartbeats 90000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

open SignRules

theorem atResidual (ρ : Fin 13 → M) (u i : T) :
    sat ρ (Signs.positive (Signs.bottom u i) (slot 10) (slot 12) 13) ↔
      Positive (ρ 2) (ρ 0) :=
  (checkAt ρ (Signs.positive (Signs.bottom u i) (slot 10) (slot 12))).trans
    (positive13 ρ (fixedFlat u i))

theorem fromTruth (ρ : Fin 7 → M) (h : sat ρ Signs.truth) (v : M) :
    Positive (ρ 0) v := by
  let w := Signs.bottom (slot 4) (slot 3)
  have holds := (checkAt ρ (Signs.holds w (slot 6))).mp h
  have valOK := (checkAt (ext v ρ) (Signs.assignment w (slot 7))).mp
    (assigned (ext v ρ) (slot 4) (slot 3) (slot 7))
  exact (positive8 (ext v ρ) (fixedFlat (slot 4) (slot 3))).mp (holdsAt ρ w holds v valOK)

end LTF.LA5
