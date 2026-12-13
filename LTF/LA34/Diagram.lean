import LTF.LA34.Binders
import LTF.LA34.Connect
import LTF.LA34.Atoms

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

private theorem positiveAt (empty : EmptySim M) (ρ : Fin 6 → M) (c e : M) :
    sat (ext e (ext c ρ)) (Signs.positive world (slot 6) (slot 7) 8) ↔
      Positive (domain ρ) c e := by
  simp only [Signs.positive,LaverReflection.each,LaverReflection.someF,
    LaverReflection.both,LaverReflection.arr,Signs.hit,sat_and,sat_ex,sat,signAt,
    Nat.reduceAdd,atomAt empty,connectAt,binderAt]
  <;> rfl

/-- The six parameters are unchanged across all suffixes and all assignments. -/
theorem truthOfEmptySim (empty : EmptySim M) (ρ : Fin 6 → M) (c : M) :
    sat (ext c ρ) Signs.truth ↔ ValidAt (domain ρ) c := by
  change sat (ext c ρ) (Signs.holds world (slot 6) 7) ↔ _
  simp only [Signs.holds,LaverReflection.each,LaverReflection.arr,sat,
    Nat.reduceAdd,assignedAt,positiveAt empty,ValidAt]

#print axioms truthOfEmptySim
end LTF.LA34
