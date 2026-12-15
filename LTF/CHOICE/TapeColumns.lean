import LTF.CHOICE.TapeRank

namespace LTF.CHOICE.Collapse
open G
variable {X : Type} {r : X → X → Prop}

/-- At key (i,b) the permissible values are all subsets of V_b.
There is no restriction on entries of L outside the rectangle of keys. -/
def ColumnValues (B : Base r) (d δ L : X) :=
  ∀ b, r b δ → ∀ i u, r i d → OP r i b u → ∀ y,
    (Reads r L u y ↔ r y (B.stage (B.succ b)))

end LTF.CHOICE.Collapse
