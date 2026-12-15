import LTF.CHOICE.CollapseStep
import LTF.CHOICE.TapeRank

/-! Canonical rank stages remove the target-level witness and
give the column bound needed to apply the collapse jump. -/
namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) (B : Base r) {d : X}

theorem smallForcing (lim : Limit r d) (small : r P.base (B.stage d))
    (reg : ∀ x, r x (B.stage d) → RegularOn r x d) :
    (∀ x, C.mem x ((C.base B).stage (C.check B d)) ↔ C.Inside (B.stage d) x) ∧
      (∀ x, C.mem x ((C.base B).stage (C.check B d)) → RegularOn C.mem x (C.check B d)) ∧
      Regular C.mem (C.check B d) :=
  C.preserveStrong B lim (B.stageAt lim.1) small reg
    ((C.base B).stageAt (C.checkOrdinal B d lim.1))

#print axioms smallForcing
end LTF.CHOICE.Poset.Context

namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Z : Type} {r : X → X → Prop} {t : Z → Z → Prop} {k : Z → X}
  {d ν L : X} (B : Base r)

theorem columnBounds (I : Initial t r k) (ord : Ordinal r ν)
    (low : ∀ z, r (k z) (B.stage ν))
    (allow : ∀ b, r b ν → ∀ y, r y (B.stage b) →
      ∀ i p, r i d → OP r i b p → Reads r L p y) :
    ColumnBounds t r k d ν L := by
  intro U
  have m := (B.memStage ord _).mp (low U)
  refine ⟨B.rank (k U),m,?_⟩
  intro x mx
  exact allow _ m _ ((B.memStage (B.rankOrd _) _).mpr (B.rankMem ((I.edge _ _).mp mx)))

#print axioms columnBounds
end LTF.CHOICE.Collapse
