import LTF.TOP3.RelativeLookRead
import LTF.TOP3.RelativeProgram
import LTF.TOP3.RelativeCompare

/-! The comparison at each index is the conjunction of the initial
test and the tests of membership at all smaller indices. -/
namespace LTF.TOP3.Command.Relative
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D F G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {A : Look P raw} {X : M}

namespace Stages
open Assembly (box finite Reads cell fromBits fromClosed Difference Member dpPath)

def stage (L : Series T h H l) (P : Slots T h M) (raw : M → M → M → Prop)
    (b v k : M) :=
  Denied L (box P) (S (S (spanSize k))) (Difference L P (spanSize k) (Member L raw (cell b v k)))

def line (L : Series T h H l) (A : Look P raw) (b v i z : M) :=
  Denied L (box P) (S (num 0)) (A.bits L) z ∧
    ∀ k, lt k i → stage L P raw b v k z

def Lines (L : Series T h H l) (A : Look P raw) (b v n : M) :=
  ∀ i, lt i n → Closed L (box P) (spanSize i) (cell b v i) ∧
    ∀ z, Admits L (box P) (spanSize i) z → (cell b v i z ↔ line L A b v i z)

theorem stageReads (R : Rows P raw) {B : Relation P (spanSize k)}
    (d : Reads L B (cell b v k)) (h : le (S (S (spanSize k))) H) :
    Reads L (same (through R B)) (stage L P raw b v k) :=
  ((d.member R).diff (le_trans (le_of_lt (lt_succ_self _)) h)).deny h

theorem copyLine {w : M} (copy : ∀ k, lt k n → cell b w k = cell b v k)
    (l : le i n) : line L A b w i = line L A b v i := by
  funext z
  apply propext
  unfold line
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply imp_congr_ctx Iff.rfl
  intro h
  unfold stage
  rw [copy k (lt_of_lt_of_le h l)]

theorem copyLines (u : Lines L A b v n)
    {w : M} (copy : ∀ k, lt k n → cell b w k = cell b v k) :
    Lines L A b w n := by
  intro i h
  rw [copy i h]
  have k := u i h
  refine ⟨k.1,fun z t => ?_⟩
  rw [copyLine (L := L) (A := A) copy (le_of_lt h)]
  exact k.2 z t

theorem closedLine (R : Rows P raw) (u : Lines L A b v i) (hi : le (spanSize i) H) :
    Closed L (box P) (spanSize i) (line L A b v i) := by
  have d := spanStart i
  have init := (A.read L).deny (le_trans d hi)
  intro x y w t
  refine ⟨(init.rep.weaken d hi).closed hi x y w t.1,?_⟩
  intro k h
  have r := spanStep h
  have low := le_trans (spanLe (le_of_lt h)) hi
  have prev := fromClosed (u k h).1 low
  have read := stageReads R prev (le_trans r hi)
  exact (read.rep.weaken r hi).closed hi x y w (t.2 k h)

#print axioms closedLine
end Stages
end LTF.TOP3.Command.Relative
