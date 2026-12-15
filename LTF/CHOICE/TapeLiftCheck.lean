import LTF.CHOICE.Scope
import LTF.CHOICE.TapeLiftAtoms

namespace LTF.CHOICE.Poset.Transport
open G Collapse
variable {X Y Γ Δ : Type} [Scope Y Δ] {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} {m : Γ → Δ} {P : Poset r} {Q : Poset s}
variable (E : Transport P Q i)
  {a b c d : Γ → X} {u v w t : Δ → Y}
include E

theorem checkEntry (x : Term i m a u) (f : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun e => P.CheckEntry (a e) (b e) (c e))
      (fun e => Q.CheckEntry (u e) (v e) (w e)) := by
  unfold CheckEntry
  apply E.map.ex
  apply E.map.ex
  apply E.map.ex
  exact .both (E.map.mem (.wk (.wk .top)) (.wk (.wk (.wk x))))
    (.both (E.map.reads (.wk (.wk (.wk f))) (.wk (.wk .top)) (.wk .top))
      (.both (E.map.mem .top E.carrier)
        (E.map.op (.wk .top) .top (.wk (.wk (.wk z))))))

theorem checkStep (x : Term i m a u) (f : Term i m b v) (z : Term i m c w) :
    Aligned s i m (fun e => P.CheckStep (a e) (b e) (c e))
      (fun e => Q.CheckStep (u e) (v e) (w e)) := by
  unfold CheckStep
  apply E.map.all
  exact .iff' (E.map.mem .top (.wk z)) (E.checkEntry (.wk x) (.wk f) .top)

theorem checkHistory (f : Term i m a u) :
    Aligned s i m (fun e => Recursion.History r P.CheckStep (a e))
      (fun e => Recursion.History s Q.CheckStep (u e)) := by
  unfold Recursion.History Recursion.TotalAt
  apply E.map.all
  apply E.map.all
  apply Aligned.imp (E.map.reads (.wk (.wk f)) (.wk .top) .top)
  apply Aligned.both
  · apply E.map.all
    apply Aligned.imp (E.map.mem .top (.wk (.wk .top)))
    apply E.map.ex
    exact E.map.reads (.wk (.wk (.wk (.wk f)))) (.wk .top) .top
  exact E.checkStep (.wk .top) (.wk (.wk f)) .top

theorem checkNameAt (B : Base r) (F : Base s) (x : X) :
    i (P.checkName B x) = Q.checkName F (i x) := by
  obtain ⟨f,h,t⟩ := P.checkValue B x
  have g := (E.checkHistory (m := i) (.param f)).agree x (validImage i x)
  exact Recursion.unique F (Q.checkRule F)
    ⟨i f,g.mp h,(E.map.readsAt f x _).mp t⟩ (Q.checkValue F _)

#print axioms checkNameAt
end LTF.CHOICE.Poset.Transport
