import LTF.LA5.SignRules

/-! Both polarities of the universal clause, including the actual valuation update. -/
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

include hw in
theorem binder8 (ρ : Fin 13 → M) :
    Check ρ (Signs.binder w (slot 8) (slot 9) (slot 10) (slot 11) (slot 12)) ↔
      Binder (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.binder,Signs.update,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,
    eqAt,ltAt,hitAt,getAt,hw.universeAt,true_and,true_implies] <;> rfl

include hw in
theorem binder13 (ρ : Fin 18 → M) :
    Check ρ (Signs.binder w (slot 13) (slot 14) (slot 15) (slot 16) (slot 17)) ↔
      Binder (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.binder,Signs.update,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,
    eqAt,ltAt,hitAt,getAt,hw.universeAt,true_and,true_implies] <;> rfl

end LTF.LA5.SignRules
