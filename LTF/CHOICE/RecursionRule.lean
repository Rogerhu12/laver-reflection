import LTF.CHOICE.Scope
import LTF.CHOICE.Collection

/-! Set recursion inside a possibly ill-founded presentation. Computations
are set graphs closed under the predecessor demands of a pure rule.
Agreement compares two such graphs on the entire overlap. -/
namespace LTF.CHOICE
open G Poset
variable {X : Type} {r : X → X → Prop}

theorem Base.induct (B : Base r) {U : X → Prop} (d : TypedPure r id U)
    (step : ∀ x, (∀ a, r a x → U a) → U x) (x : X) : U x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h,l⟩ := B.rows.minimum (B.sep _ (.neg d)) (foundedW B.foundation x) no
  exact h (step a (fun b m => Classical.byContradiction (l b m)))

namespace Recursion
variable {F : X → X → X → Prop} {a b c x y z f g : X}

def TotalAt (r : X → X → Prop) (f x : X) :=
  ∀ a, r a x → ∃ b, Reads r f a b

def SameAt (r : X → X → Prop) (x f g : X) :=
  ∀ a, r a x → ∀ b, Reads r f a b ↔ Reads r g a b

structure Rule (r : X → X → Prop) (F : X → X → X → Prop) : Prop where
  pure : Formula₃ r F
  localEq : ∀ {x f g y}, SameAt r x f g → F x f y → F x g y
  single : ∀ {x f y z}, F x f y → F x f z → y = z
  total : ∀ x f, TotalAt r f x → ∃ y, F x f y

def History (r : X → X → Prop) (F : X → X → X → Prop) (f : X) :=
  ∀ x y, Reads r f x y → TotalAt r f x ∧ F x f y

def Computes (r : X → X → Prop) (F : X → X → X → Prop) (x y : X) :=
  ∃ f, History r F f ∧ Reads r f x y

theorem historyPure (L : Rule r F) : Unary r (History r F) := by
  intro Γ instScope u hu
  unfold History TotalAt
  apply TypedPure.all
  apply TypedPure.all
  apply TypedPure.imp (TypedPure.reads (.wk (.wk hu)) (.wk .top) .top)
  apply TypedPure.both
  · apply TypedPure.all
    apply TypedPure.imp (.mem .top (.wk (.wk .top)))
    apply TypedPure.ex
    exact TypedPure.reads (.wk (.wk (.wk (.wk hu)))) (.wk .top) .top
  exact L.pure (.wk .top) (.wk (.wk hu)) .top

theorem computesPure (L : Rule r F) : Binary r (Computes r F) := by
  intro Γ instScope u v hu hv
  unfold Computes
  apply TypedPure.ex
  exact .both (historyPure L .top) (TypedPure.reads .top (.wk hu) (.wk hv))

theorem agree (B : Base r) (L : Rule r F) (h : History r F f) (k : History r F g)
    (i : Reads r f x y) (j : Reads r g x z) : y = z := by
  let Q := fun t => ∀ u v, Reads r f t u → Reads r g t v → u = v
  have d : TypedPure r id Q := by
    unfold Q
    apply TypedPure.all
    apply TypedPure.all
    exact .imp (TypedPure.reads (.param f) (.wk (.wk .root)) (.wk .top))
      (.imp (TypedPure.reads (.param g) (.wk (.wk .root)) .top) (.eq (.wk .top) .top))
  suffices Q x from this _ _ i j
  apply B.induct d
  intro t ih u v l m
  obtain ⟨af,bf⟩ := h _ _ l
  obtain ⟨ag,bg⟩ := k _ _ m
  refine L.single (f := g) ?_ bg
  refine L.localEq ?_ bf
  intro a ma b
  constructor
  · intro w
    obtain ⟨c,e⟩ := ag a ma
    rw [ih a ma b c w e]
    exact e
  intro w
  obtain ⟨c,e⟩ := af a ma
  rw [← ih a ma c b e w]
  exact e

theorem unique (B : Base r) (L : Rule r F) (h : Computes r F x y)
    (k : Computes r F x z) : y = z := by
  obtain ⟨_,i,l⟩ := h
  obtain ⟨_,j,m⟩ := k
  exact agree B L i j l m

theorem sync (B : Base r) (L : Rule r F) (h : History r F f)
    (m : TotalAt r f x) (grows : ∀ a b, Reads r f a b → Reads r g a b)
    (safe : ∀ a, r a x → ∀ b, Reads r g a b → Computes r F a b) : SameAt r x f g := by
  intro a i b
  refine ⟨grows _ _,?_⟩
  intro v
  obtain ⟨c,k⟩ := m _ i
  rw [unique B L (safe _ i _ v) ⟨f,h,k⟩]
  exact k

#print axioms agree
end Recursion
end LTF.CHOICE
