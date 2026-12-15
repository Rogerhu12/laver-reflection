import LTF.CHOICE.CollapseNetwork

/-! Both the name and the filter vary when bounding a family
of first witness stages inside the terminal extension. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Γ : Type} {r : X → X → Prop}

theorem uniformGood {F h : Γ → X} (u : Var id F) (hh : Var id h) :
    Pure r id (fun e => Good r (F e) (h e)) := by
  unfold Good
  apply Pure.all
  apply Pure.all
  apply Pure.imp (Pure.reads (.wk (.wk hh)) (.wk .top) .top)
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.imp (Pure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    apply Pure.imp (.mem .top (.wk (.wk (.wk (.wk u)))))
    apply Pure.ex
    exact .both (Pure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk (.wk .top)) .top)
      (.mem .top (.wk (.wk (.wk .top))))
  apply Pure.all
  apply Pure.imp (.mem .top (.wk .top))
  apply Pure.ex
  apply Pure.ex
  exact .both (Pure.reads (.wk (.wk (.wk (.wk .top)))) (.wk .top) .top)
    (.both (.mem .top (.wk (.wk (.wk (.wk (.wk u))))))
      (Pure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk .top) (.wk (.wk .top))))

theorem uniformValue (r : X → X → Prop) : Formula₃ r (Value r) := by
  intro Δ u x y hu hx hy
  unfold Value
  apply Pure.ex
  exact .both (uniformGood (.wk hu) .top) (Pure.reads .top (.wk hx) (.wk hy))

#print axioms uniformValue
end LTF.CHOICE.Collapse.Valuation
