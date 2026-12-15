import LTF.CHOICE.LiftOrderFormula

/-! Agreement on the initial segment suffices to transfer both the
carrier and its order graph. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

namespace OrderCode
variable (A : OrderCode)

private theorem graphSubset (B : Base r) {g' : X}
    (pairs : ∀ z, r z g → ∃ x y, OP r x y z)
    (h : ∀ x y, Reads r g x y → Reads r g' x y) (z : X) (m : r z g) : r z g' := by
  obtain ⟨x,y,o⟩ := pairs z m
  obtain ⟨w,k,q⟩ := h x y ⟨z,m,o⟩
  rwa [B.toSets.pairEq o q]

theorem unique (B : Base r) {b' g' : X}
    (h : A.Test r S t b g) (k : A.Test r S t b' g') : b = b' ∧ g = g' := by
  obtain ⟨_,m,l,q⟩ := h
  obtain ⟨_,m',l',q'⟩ := k
  have ha := B.ext b b' (fun x => (m x).trans (m' x).symm)
  subst b'
  have eq (x y : X) := (q x y).trans (q' x y).symm
  exact ⟨rfl,B.ext g g' fun w => ⟨graphSubset B l (fun x y => (eq x y).mp) w,
    graphSubset B l' (fun x y => (eq x y).mpr) w⟩⟩

theorem goodLocal (cl : Closed r t) (u : Recursion.SameAt r t S S')
    (h : A.Good r S t x) : A.Good r S' t x := by
  refine ⟨h.1,?_,?_⟩
  · intro i m n v
    obtain ⟨γ,d,ν,k,l,pool,b,g,e,f⟩ := h.2.1 i m n v
    exact ⟨γ,d,ν,k,l,pool,b,g,e.changeAt u m,f⟩
  intro i m j
  apply h.2.2 i m
  apply j.localEq
  intro a n z
  apply Iff.symm
  apply u
  rcases m with l|rfl
  · exact cl i l a n
  exact n

theorem edgeLocal (u : Recursion.SameAt r t S S')
    (h : ∀ i, r i t → A.AtEdge r S i x y) : ∀ i, r i t → A.AtEdge r S' i x y := by
  intro i m
  obtain ⟨b,g,p,e,v,⟨γ,d,ν,k,l,pool,w⟩,z⟩ := h i m
  exact ⟨b,g,p,e,v,⟨γ,d,ν,k,l,pool,w.changeAt u m⟩,z⟩

theorem localEq (h : A.Test r S t b g) (k : Recursion.SameAt r t S S') :
    A.Test r S' t b g := by
  have s : Recursion.SameAt r t S' S := fun i m z => (k i m z).symm
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · intro x
    exact (h.2.1 x).trans ⟨A.goodLocal h.1 k,A.goodLocal h.1 s⟩
  intro x y
  apply (h.2.2.2 x y).trans
  exact ⟨fun z => ⟨z.1,z.2.1,A.edgeLocal k z.2.2⟩,
    fun z => ⟨z.1,z.2.1,A.edgeLocal s z.2.2⟩⟩

#print axioms unique
#print axioms localEq
end OrderCode
end LTF.CHOICE.Syntax
