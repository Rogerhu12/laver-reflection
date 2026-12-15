import LTF.CHOICE.LiftOrderGood

/-! The computed forcing order agrees with one fixed formula on all
initial segments, including a possible direct limit at the final cut. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

namespace OrderCode
variable (A : OrderCode)
variable {D : Policy P} {U : Parameters X}

theorem compareIff (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (sub : ∀ j, r j t → r j D.tail)
    (empty : ∀ p : P.Cond, ∀ z, ¬ r z p.val)
    (rows : ∀ i, r i t → AlignedAt U r levels f S i) (x y : L.Cond) :
    D.Le t f x.val y.val ↔ ∀ i, r i t → A.AtEdge r S i x.val y.val := by
  constructor
  · intro h i m
    exact (A.edgeIff B w F (rows i m) m (sub i m) empty x y).mpr (h.2 i (sub i m) m)
  intro h
  have eq : (F.head x).val = (F.head y).val :=
    B.ext _ _ fun z => ⟨fun k => (empty (F.head x) z k).elim,
      fun k => (empty (F.head y) z k).elim⟩
  refine ⟨⟨_,_,(F.head x).property,(F.head y).property,F.extra x,F.extra y,?_⟩,?_⟩
  · rw [eq]
    exact P.refl _ (F.head y).property
  intro i n m
  exact (A.edgeIff B w F (rows i m) m n empty x y).mp (h i m)

theorem test (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (ord : Ordinal r t) (sub : ∀ j, r j t → r j D.tail)
    (empty : ∀ p : P.Cond, ∀ z, ¬ r z p.val) (ne : Nonempty P.Cond)
    (limits : ∀ i, r i D.direct → Limit r i)
    (direct : ∀ i, r i t ∨ i = t → (r i D.direct ↔ Direct r S i))
    (rows : ∀ i, r i t → AlignedAt U r levels f S i) : A.Test r S t L.base L.graph := by
  refine ⟨F.closed,?_,F.last.2.1,?_⟩
  · intro x
    apply (F.last.1 x).trans
    exact ⟨A.ofGood B w F sub empty direct rows,
      A.toGood B w F ord sub empty ne limits direct rows⟩
  intro x y
  apply (F.last.2.2 x y).trans
  constructor
  · rintro ⟨m,n,h⟩
    exact ⟨m,n,(A.compareIff B w F sub empty rows ⟨x,m⟩ ⟨y,n⟩).mp h⟩
  rintro ⟨m,n,h⟩
  exact ⟨m,n,(A.compareIff B w F sub empty rows ⟨x,m⟩ ⟨y,n⟩).mpr h⟩

#print axioms test
end OrderCode
end LTF.CHOICE.Syntax
