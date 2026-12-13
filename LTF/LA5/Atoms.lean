import LTF.LA5.SignRules

/-! Atomic clauses in the two ambient contexts. -/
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
theorem atomic8 (ρ : Fin 13 → M) :
    Check ρ (Signs.atomic w (slot 10) (slot 11) (slot 12)) ↔
      Atom (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.atomic,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,eqAt,equivAt,
    getAt,hitAt,hw.unequal,hw.unrelated] <;> rfl

include hw in
theorem atomic13 (ρ : Fin 18 → M) :
    Check ρ (Signs.atomic w (slot 15) (slot 16) (slot 17)) ↔
      Atom (ρ 2) (ρ 1) (ρ 0) := by
  simp only [Signs.atomic,Signs.value,eitherF,allAt,existAt,yes,negative,arrow,eqAt,equivAt,
    getAt,hitAt,hw.unequal,hw.unrelated] <;> rfl

end LTF.LA5.SignRules
