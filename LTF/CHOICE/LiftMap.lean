import LTF.CHOICE.Scope
import LTF.CHOICE.LiftCutInitial
import LTF.CHOICE.CollapseAtoms

/-! Transfer of the initial-segment graph under a Tarski-Vaught map. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X Y Z : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {t : Z → Z → Prop} {J : X → Y} {I : X → Z} {x y z i : X}

namespace Stock

theorem trimAligned {Γ Δ : Type} [Scope Y Δ] {m : Γ → Δ} {a b c : Γ → X} {u v w : Δ → Y}
    (E : Collapse.TVMap r s J) (l : Collapse.Term J m a u)
    (k : Collapse.Term J m b v) (h : Collapse.Term J m c w) :
    Collapse.Aligned s J m (fun e => Trim r (a e) (b e) (c e))
      (fun e => Trim s (u e) (v e) (w e)) := by
  unfold Trim
  apply E.all
  apply Collapse.Aligned.iff' (E.mem .top (.wk h))
  apply Collapse.Aligned.both (E.mem .top (.wk k))
  apply E.ex
  apply E.ex
  exact .both (E.mem (.wk .top) (.wk (.wk (.wk l))))
    (E.op (.wk .top) .top (.wk (.wk .top)))

theorem trimTransfer (E : Collapse.TVMap r s J) :
    Trim r i x y ↔ Trim s (J i) (J x) (J y) :=
  (trimAligned (m := J) E (.param i) (.param x) (.param y)).agree i (Collapse.validImage J i)

theorem trimImage (D : Initial r t I) (E : Collapse.TVMap r s J) :
    Trim t (I i) (I x) (I y) ↔ Trim s (J i) (J x) (J y) :=
  (initialTrim D).symm.trans (trimTransfer E)

end Stock
#print axioms Stock.trimImage
end LTF.CHOICE.Lift
