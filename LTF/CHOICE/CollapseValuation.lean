import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseOld

/-! Internal evidence for evaluating a name at an arbitrary set F.
The evidence is bidirectional and local, so it survives both unions
and initial embeddings. -/
namespace LTF.CHOICE.Collapse.Valuation
open LTF.G
variable {X Γ : Type} [Scope X Γ] {r : X → X → Prop} {F f g x y z : X}

def Good (r : X → X → Prop) (F f : X) :=
  ∀ x y, Reads r f x y →
    (∀ a p, Reads r x a p → r p F → ∃ b, Reads r f a b ∧ r b y) ∧
    (∀ b, r b y → ∃ a p, Reads r x a p ∧ r p F ∧ Reads r f a b)

def Value (r : X → X → Prop) (F x y : X) :=
  ∃ f, Good r F f ∧ Reads r f x y

theorem goodPure (F : X) {h : Γ → X} (hh : SlotVar id h) :
    TypedPure r id (fun e => Good r F (h e)) := by
  unfold Good
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk hh)) (.wk .top) .top)
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.all
    apply TypedPure.imp (TypedPure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    apply TypedPure.imp (.mem .top (.param F))
    apply TypedPure.ex
    exact .both (TypedPure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk (.wk .top)) .top)
      (.mem .top (.wk (.wk (.wk .top))))
  apply TypedPure.all
  apply TypedPure.imp (.mem .top (.wk .top))
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (TypedPure.reads (.wk (.wk (.wk (.wk .top)))) (.wk .top) .top)
    (.both (.mem .top (.param F)) (TypedPure.reads (.wk (.wk (.wk (.wk (.wk hh)))))
      (.wk .top) (.wk (.wk .top))))

theorem valueFormula (r : X → X → Prop) (F : X) : Formula r (Value r F) := by
  intro Γ instScope x y hx hy
  unfold Value
  apply TypedPure.ex
  exact .both (goodPure F .top) (TypedPure.reads .top (.wk hx) (.wk hy))

theorem Good.includeEntry (h : Good r F f) (inc : ∀ u v, Reads r f u v → Reads r g u v)
    (e : Reads r f x y) :
    (∀ a p, Reads r x a p → r p F → ∃ b, Reads r g a b ∧ r b y) ∧
    (∀ b, r b y → ∃ a p, Reads r x a p ∧ r p F ∧ Reads r g a b) := by
  obtain ⟨up,down⟩ := h x y e
  constructor
  · intro a p k m
    obtain ⟨b,u,v⟩ := up a p k m
    exact ⟨b,inc _ _ u,v⟩
  intro b m
  obtain ⟨a,p,k,l,u⟩ := down b m
  exact ⟨a,p,k,l,inc _ _ u⟩

theorem Value.unique (h : Value r F x y) (B : Base r) (k : Value r F x z) : y = z := by
  let Q := fun a => ∃ b c, Value r F a b ∧ Value r F a c ∧ ¬ b = c
  have dp : Unary r Q := by
    intro Γ instScope t ht
    unfold Q
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (valueFormula r F (.wk (.wk ht)) (.wk .top))
      (.both (valueFormula r F (.wk (.wk ht)) .top) (.neg (.eq (.wk .top) .top)))
  apply Classical.byContradiction
  intro no
  obtain ⟨a,⟨b,c,⟨f,d,e⟩,⟨g,l,m⟩,ne⟩,first⟩ :=
    nameMinimum B.rows B.sep B.foundation dp ⟨x,y,z,h,k,no⟩
  apply ne
  apply B.ext
  intro w
  constructor
  · intro mw
    obtain ⟨u,p,o,q,i⟩ := (d _ _ e).2 w mw
    obtain ⟨v,j,mv⟩ := (l _ _ m).1 u p o q
    have eq : w = v := Classical.byContradiction
      (fun vne => first u p o ⟨w,v,⟨f,d,i⟩,⟨g,l,j⟩,vne⟩)
    exact eq.symm ▸ mv
  intro mw
  obtain ⟨u,p,o,q,i⟩ := (l _ _ m).2 w mw
  obtain ⟨v,j,mv⟩ := (d _ _ e).1 u p o q
  have eq : w = v := Classical.byContradiction
    (fun vne => first u p o ⟨w,v,⟨g,l,i⟩,⟨f,d,j⟩,vne⟩)
  exact eq.symm ▸ mv

#print axioms Value.unique
end LTF.CHOICE.Collapse.Valuation
