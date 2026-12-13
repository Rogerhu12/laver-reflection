import LTF.Endpoint.Fixed
import LTF.LA34.Rules

namespace LTF.LA34
open Laver.Arith LTF.A.Model LTF.Endpoint
open LTF.Endpoint.Signs (Frame)
open LaverReflection (T slot N)
open LTF.G.UnitPA.Coded (sat_read)
open LTF.F.Joint.Decode (signAt)

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {M : Type} [Ops M] {n : Nat}

variable [IsPA M]

theorem connectAt (σ : Fin 13 → M) :
    sat σ (Signs.propositional (slot 9) (slot 10) (slot 11) (slot 12) 13) ↔
      Connectives (σ 3) (σ 2) (σ 1) (σ 0) := by
  simp only [Signs.propositional, LaverReflection.each, LaverReflection.both,
    LaverReflection.arr, LaverReflection.iffF, LaverReflection.no, LaverReflection.eqn,
    Signs.hit, sat_and, sat_iff, sat, signAt]
  <;> rfl

end LTF.LA34
