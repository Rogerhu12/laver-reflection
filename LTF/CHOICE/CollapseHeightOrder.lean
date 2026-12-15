import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseHartogsLimit
import LTF.CHOICE.CollapseBoxes

/-! Compare keys first by how early they enter a smaller square.
At equal height, use the existing lexicographic order. -/
namespace LTF.CHOICE.Collapse.Hartogs
open LTF.G
variable {X : Type} {r : X → X → Prop} {a b c d f g i j W x y K u : X}

def Inside (r : X → X → Prop) (u x : X) :=
  ∃ i j, r i u ∧ r j u ∧ OP r i j x

def Before (r : X → X → Prop) (b x y : X) :=
  ∃ u, r u b ∧ Inside r u x ∧ ¬ Inside r u y

def OrderAt (r : X → X → Prop) (b x y : X) :=
  Before r b x y ∨ ¬ Before r b y x ∧ Lex r x y

theorem insideFormula (r : X → X → Prop) : Formula r (Inside r) := by
  intro Γ instScope u x hu hx
  unfold Inside
  apply TypedPure.ex
  apply TypedPure.ex
  exact .both (.mem (.wk .top) (.wk (.wk hu))) (.both (.mem .top (.wk (.wk hu)))
    (TypedPure.op (.wk .top) .top (.wk (.wk hx))))

theorem beforeFormula (r : X → X → Prop) (b : X) : Formula r (Before r b) := by
  intro Γ instScope x y hx hy
  unfold Before
  apply TypedPure.ex
  exact .both (.mem .top (.param b))
    (.both (insideFormula r .top (.wk hx)) (.neg (insideFormula r .top (.wk hy))))

theorem orderFormula (r : X → X → Prop) (b : X) : Formula r (OrderAt r b) := by
  intro Γ instScope x y hx hy
  exact .either (beforeFormula r b hx hy)
    (.both (.neg (beforeFormula r b hy hx)) (lexFormula r hx hy))

theorem Inside.mono (h : Inside r u x) (m : r u a) (o : Closed r a) : Inside r a x := by
  obtain ⟨i,j,e,k,q⟩ := h
  exact ⟨i,j,o u m i e,o u m j k,q⟩

theorem insideSome (lim : Limit r b) (p : Product r b b K) (m : r x K) :
    ∃ u, r u b ∧ Inside r u x := by
  obtain ⟨i,j,mi,mj,e⟩ := (p x).mp m
  obtain ⟨u,mu,l,k⟩ := commonAbove lim mi mj
  exact ⟨u,mu,i,j,l,k,e⟩

theorem orderCompare (S : Sets r) (p : Product r b b K) (o : Ordinal r b)
    (mx : r x K) (my : r y K) :
    x = y ∨ OrderAt r b x y ∨ OrderAt r b y x := by
  by_cases h : Before r b x y
  · exact .inr (.inl (.inl h))
  by_cases k : Before r b y x
  · exact .inr (.inr (.inl k))
  rcases p.compare S o o mx my with e|e|e
  · exact .inl e
  · exact .inr (.inl (.inr ⟨k,e⟩))
  exact .inr (.inr (.inr ⟨h,e⟩))

#print axioms orderCompare
end LTF.CHOICE.Collapse.Hartogs
