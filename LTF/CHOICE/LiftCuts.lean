import LTF.CHOICE.Scope
import LTF.CHOICE.LiftUpper

/-! One ground graph stores every prefix map. Collection merely gives
a bound. There is no need to select one presentation per coordinate. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

def Stores (r : X → X → Prop) (a i g : X) :=
  ∀ x y, r x a → (Reads r g x y ↔ Trim r i x y)

theorem storesFormula (r : X → X → Prop) (a : X) : Formula r (Stores r a) := by
  intro Δ instScope i g hi hg
  unfold Stores
  apply TypedPure.all
  apply TypedPure.all
  exact .imp (.mem (.wk .top) (.param a))
    (.iff' (TypedPure.reads (.wk (.wk hg)) (.wk .top) .top)
      (trimFormula r (.wk (.wk hi)) (.wk .top) .top))

theorem stores (S : Sets r) (a i : X) : ∃ g, Stores r a i g := by
  obtain ⟨u,e⟩ := S.union a
  obtain ⟨b,h⟩ := S.power u
  have d : Formula r (Trim r i) := by
    intro Δ instScope x y hx hy
    exact trimFormula r (.param i) hx hy
  obtain ⟨g,_,l⟩ := S.pack d a b
  refine ⟨g,?_⟩
  intro x y m
  rw [l,and_iff_right m]
  refine ⟨And.right,fun k => ⟨(h y).mpr ?_,k⟩⟩
  intro z t
  exact (e z).mpr ⟨x,m,((k z).mp t).1⟩

theorem cutTable (S : Base r) :
    ∃ cuts, ∀ (i : Sites r tail) (x : Point r a) y,
      (∃ g, Reads r cuts i.val g ∧ Reads r g x.val y) ↔ (F.cut i x).val = y := by
  obtain ⟨u,h⟩ := S.collect (Stores r a) (storesFormula r a) tail
  obtain ⟨cuts,_,l⟩ := F.sets.pack (P := Stores r a) (storesFormula r a) tail u
  refine ⟨cuts,?_⟩
  intro i x y
  constructor
  · rintro ⟨g,m,k⟩
    have e := ((l _ _).mp m).2.2
    exact (F.trimmed i x).unique F.sets ((e _ _ x.property).mp k)
  intro b
  obtain ⟨g,m,k⟩ := h i.val i.property (stores F.sets a i.val)
  refine ⟨g,(l _ _).mpr ⟨i.property,m,k⟩,(k _ _ x.property).mpr ?_⟩
  rw [← b]
  exact F.trimmed i x

end Family
end Stock
#print axioms Stock.Family.cutTable
end LTF.CHOICE.Lift
