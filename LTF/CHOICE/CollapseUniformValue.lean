import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseNetwork

/-! Both the name and the filter vary when bounding a family
of first witness stages inside the terminal extension. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop}

theorem uniformGood {F h : Γ → X} (u : SlotVar id F) (hh : SlotVar id h) :
    TypedPure r id (fun e => Good r (F e) (h e)) := by
  unfold Good
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk hh)) (.wk .top) .top)
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.imp (TypedPure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    apply TypedPure.imp (.mem .top (.wk (.wk (.wk (.wk u)))))
    apply TypedPure.ex
    exact .both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk (.wk .top)) .top)
      (.mem .top (.wk (.wk (.wk .top))))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk .top))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.wk (.wk (.wk (.wk .top)))) (.wk .top) .top)
    (.both (.mem .top (.wk (.wk (.wk (.wk (.wk u))))))
      (TypedPure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk .top) (.wk (.wk .top))))

theorem uniformValue (r : X → X → Prop) : Formula₃ r (Value r) := by
  intro Γ instScope u x y hu hx hy
  unfold Value
  apply TypedPure.ex
  exact .both (uniformGood (.wk hu) .top) (TypedPure.reads .top (.wk hx) (.wk hy))

#print axioms uniformValue
end LTF.CHOICE.Collapse.Valuation
