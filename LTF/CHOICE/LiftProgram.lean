import LTF.CHOICE.LiftUnion

/-! The two separate obligations on a uniform union name are its
ground support and the size of the family of coordinate names. A
fallback value is allowed whenever the union would be illegal. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}
variable {I K V L : Type} {π : Projection A B} {r : X}
  {T : Tail π I K V} {D : Name π r}

variable {N : Type}

/-- L indexes the direct limits, including the last cut when direct. -/
structure Limits (I L : Type) where
  below : L → I → Prop
  before : I → I → Prop

def Limits.Bounded (J : Limits I L) (l : L) (S : I → Prop) :=
  ∃ b, J.below l b ∧ ∀ i, J.below l i → S i → J.before i b

theorem Limits.shrink {J : Limits I L} {l : L} {S R : I → Prop} (b : J.Bounded l S)
    (h : ∀ i, R i → S i) : J.Bounded l R := by
  obtain ⟨m,e,f⟩ := b
  exact ⟨m,e,fun i v a => f i v (h i a)⟩

/-- Equality of labels means literal equality of the names at this
coordinate. Size is a predicate about such names in a prefix extension.
The argument Y of the family is a stronger prefix making a decision. -/
structure Layout (I L Y N : Type) where
  limits : Limits I L
  support : Y → I → Prop
  label : I → Y → N
  small : I → (Y → N → Prop) → Prop
  shrink : ∀ {i} {R S : Y → N → Prop}, small i S →
    (∀ t n, R t n → S t n) → small i R
  one : ∀ i n, small i (fun _ m => m = n)

namespace Layout
variable (J : Layout I L Y N)

def Active (D : Name π r) (i : I) := ∃ s p, D.holds s p ∧ J.support p i

def Names (D : Name π r) (i : I) (t : Y) (n : N) :=
  ∃ p, D.holds (π.down t) p ∧ J.label i p = n

def Admissible (D : Name π r) := ∀ l, J.limits.Bounded l (J.Active D)

def Thin (D : Name π r) := ∀ i, J.small i (J.Names D i)

end Layout

/-- The family of names is fixed uniformly before the comparison
argument. The assembly operation only needs the support bound.
The collapse legality criterion only needs the size bound, the
stronger-prefix tests of functionality, and the base condition. -/
structure Program (T : Tail π I K V) (J : Layout I L Y N) (D : Name π r) where
  value : I → Y → K → V → Prop
  legal : I → Y → Prop
  assemble : J.Admissible D → ∃ q, π.down q = r ∧
    ∀ i t x y, value i t x y → T.cell i t q x y
  regular : ∀ i t, A.le (π.down t) r → J.small i (J.Names D i) →
    (∀ u, (T.pre i).le u t → T.Single D i u) → legal i t
  unionValue : ∀ i t, legal i t → ∀ x y, T.pool D i t x y → value i t x y

variable {J : Layout I L Y N}
theorem Program.write (c : Program T J D) (a : J.Admissible D) (n : J.Thin D) :
    ∃ q, T.Written D q := by
  obtain ⟨q,b,h⟩ := c.assemble a
  refine ⟨q,b,?_⟩
  intro i t l s x y e
  exact h i t x y (c.unionValue i t (c.regular i t l (n i) s) x y e)

theorem unionExists (d : D.Directed) (c : Program T J D)
    (a : J.Admissible D) (n : J.Thin D)
    (internal : ∀ q, T.index.internal (T.Extend D q)) : ∃ q, D.Bound q := by
  obtain ⟨q,w⟩ := c.write a n
  exact ⟨q,Tail.unionBound d w (internal q)⟩

#print axioms unionExists
end LTF.CHOICE.Lift
