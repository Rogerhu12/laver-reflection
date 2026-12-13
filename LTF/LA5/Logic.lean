import LTF.LA5.SignRules

/-! Propositional closure on the unchanged pair of visit and sign masks. -/
namespace LTF.LA5.SignRules
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.F.Joint.Decode (signAt)
open LTF.G.UnitPA.Coded (sat_read)
open LaverReflection (T slot N each someF no both eitherF arr eqn iffF less)

set_option maxRecDepth 4096
set_option pp.proofs false
set_option maxHeartbeats 70000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

variable {w : Signs.World} (hw : Flat (M := M) w)

theorem connectives8 (ρ : Fin 13 → M) :
    Check ρ (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12)) ↔
      Connectives (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.propositional,allAt,yes,negative,arrow,eqAt,equivAt,hitAt] <;> rfl

theorem connectives13 (ρ : Fin 18 → M) :
    Check ρ (Signs.propositional (slot 14) (slot 15) (slot 16) (slot 17)) ↔
      Connectives (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.propositional,allAt,yes,negative,arrow,eqAt,equivAt,hitAt] <;> rfl

end LTF.LA5.SignRules
