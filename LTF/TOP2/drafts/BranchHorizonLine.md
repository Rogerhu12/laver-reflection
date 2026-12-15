import LTF.TOP2.BranchHorizonLadder

/-!
# One line in the arithmetic table

The added column of seed tests is fixed before the construction.
The other columns use the original membership and discrepancy
addresses, so every reference to a computed cell is strictly earlier.
-/
namespace LTF.TOP3.Command.Relative.Horizon
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
open Heredity (Rows)
open Names (Fits fits_iff fitsDef)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {C D G : M → M}
  {raw : M → M → M → Prop} {R : Rows P raw}

variable {F : Seed L P} {X : M}

namespace Tabulate
open Assembly (box finite Reads cell fromBits fromClosed)
open Stages (stage stageReads)

def line (L : Series T h H l) (raw : M → M → M → Prop) (F : Seed L P) (b v i z : M) :=
  F.bits i z ∧ ∀ k, lt k i → stage L P raw b v k z

def Lines (L : Series T h H l) (raw : M → M → M → Prop) (F : Seed L P) (b v n : M) :=
  ∀ i, lt i n → Closed L (box P) (spanSize i) (cell b v i) ∧
    ∀ z, Admits L (box P) (spanSize i) z → (cell b v i z ↔ line L raw F b v i z)

theorem copyLine {w : M} (copy : ∀ k, lt k n → cell b w k = cell b v k)
    (l : le i n) : line L raw F b w i = line L raw F b v i := by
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

theorem copyLines (u : Lines L raw F b v n)
    {w : M} (copy : ∀ k, lt k n → cell b w k = cell b v k) :
    Lines L raw F b w n := by
  intro i h
  rw [copy i h]
  have k := u i h
  refine ⟨k.1,fun z t => ?_⟩
  rw [copyLine (L := L) (raw := raw) (F := F) copy (le_of_lt h)]
  exact k.2 z t

theorem closedLine (R : Rows P raw) (u : Lines L raw F b v i) (hi : le (spanSize i) H) :
    Closed L (box P) (spanSize i) (line L raw F b v i) := by
  have init := F.read i hi
  intro x y w t
  refine ⟨init.rep.closed hi x y w t.1,?_⟩
  intro k h
  have r := spanStep h
  have low := le_trans (spanLe (le_of_lt h)) hi
  have prev := fromClosed (u k h).1 low
  have read := stageReads R prev (le_trans r hi)
  exact (read.rep.weaken r hi).closed hi x y w (t.2 k h)

#print axioms closedLine
end Tabulate
end LTF.TOP3.Command.Relative.Horizon

