import LTF.CHOICE.CollapseEmbedding

/-! Deleting invalid conditions recursively.  The cleaned name
has no additional entries when interpreted in a larger product. -/
namespace LTF.CHOICE.Collapse.Trim
open LTF.G
variable {X Γ : Type} {r : X → X → Prop} {A f g x y z : X}

def Good (r : X → X → Prop) (A f : X) :=
  ∀ x y, Reads r f x y →
    (∀ a p, Reads r x a p → r p A → ∃ b, Reads r f a b ∧ Reads r y b p) ∧
    (∀ u, r u y → ∃ a p b, Reads r x a p ∧ r p A ∧ Reads r f a b ∧ OP r b p u)

def Result (r : X → X → Prop) (A x y : X) :=
  ∃ f, Good r A f ∧ Reads r f x y

theorem goodPure (A : X) {h : Γ → X} (hh : Var id h) :
    Pure r id (fun e => Good r A (h e)) := by
  unfold Good
  apply Pure.all
  apply Pure.all
  apply Pure.imp (Pure.reads (.wk (.wk hh)) (.wk .top) .top)
  apply Pure.both
  · apply Pure.all
    apply Pure.all
    apply Pure.imp (Pure.reads (.wk (.wk (.wk .top))) (.wk .top) .top)
    apply Pure.imp (.mem .top (.param A))
    apply Pure.ex
    exact .both (Pure.reads (.wk (.wk (.wk (.wk (.wk hh))))) (.wk (.wk .top)) .top)
      (Pure.reads (.wk (.wk (.wk .top))) .top (.wk .top))
  apply Pure.all
  apply Pure.imp (.mem .top (.wk .top))
  apply Pure.ex
  apply Pure.ex
  apply Pure.ex
  exact .both (Pure.reads (.wk (.wk (.wk (.wk (.wk .top))))) (.wk (.wk .top)) (.wk .top))
    (.both (.mem (.wk .top) (.param A))
      (.both (Pure.reads (.wk (.wk (.wk (.wk (.wk (.wk hh)))))) (.wk (.wk .top)) .top)
        (Pure.op .top (.wk .top) (.wk (.wk (.wk .top))))))

theorem resultFormula (r : X → X → Prop) (A : X) : Formula r (Result r A) := by
  intro Γ x y hx hy
  unfold Result
  apply Pure.ex
  exact .both (goodPure A .top) (Pure.reads .top (.wk hx) (.wk hy))

theorem Good.includeEntry (h : Good r A f) (inc : ∀ u v, Reads r f u v → Reads r g u v)
    (e : Reads r f x y) :
    (∀ a p, Reads r x a p → r p A → ∃ b, Reads r g a b ∧ Reads r y b p) ∧
    (∀ u, r u y → ∃ a p b, Reads r x a p ∧ r p A ∧ Reads r g a b ∧ OP r b p u) := by
  obtain ⟨up,down⟩ := h x y e
  constructor
  · intro a p k m
    obtain ⟨b,u,v⟩ := up a p k m
    exact ⟨b,inc _ _ u,v⟩
  intro w m
  obtain ⟨a,p,b,k,l,u,v⟩ := down w m
  exact ⟨a,p,b,k,l,inc _ _ u,v⟩

theorem Result.unique (h : Result r A x y) (B : Base r) (k : Result r A x z) : y = z := by
  let Q := fun a => ∃ b c, Result r A a b ∧ Result r A a c ∧ ¬ b = c
  have dp : Unary r Q := by
    intro Δ t ht
    unfold Q
    apply Pure.ex
    apply Pure.ex
    exact .both (resultFormula r A (.wk (.wk ht)) (.wk .top))
      (.both (resultFormula r A (.wk (.wk ht)) .top) (.neg (.eq (.wk .top) .top)))
  apply Classical.byContradiction
  intro no
  obtain ⟨a,⟨b,c,⟨f,d,e⟩,⟨g,l,m⟩,ne⟩,first⟩ :=
    nameMinimum B.rows B.sep B.foundation dp ⟨x,y,z,h,k,no⟩
  apply ne
  apply B.ext
  intro w
  constructor
  · intro mw
    obtain ⟨u,p,v,o,q,i,pair⟩ := (d _ _ e).2 w mw
    obtain ⟨v',j,s,t,pair'⟩ := (l _ _ m).1 u p o q
    have eq : v = v' := Classical.byContradiction
      (fun vne => first u p o ⟨v,v',⟨f,d,i⟩,⟨g,l,j⟩,vne⟩)
    subst v'
    exact B.pairEq pair' pair ▸ t
  intro mw
  obtain ⟨u,p,v,o,q,i,pair⟩ := (l _ _ m).2 w mw
  obtain ⟨v',j,s,t,pair'⟩ := (d _ _ e).1 u p o q
  have eq : v = v' := Classical.byContradiction
    (fun vne => first u p o ⟨v,v',⟨g,l,i⟩,⟨f,d,j⟩,vne⟩)
  subst v'
  exact B.pairEq pair' pair ▸ t

#print axioms Result.unique
end LTF.CHOICE.Collapse.Trim
