import LTF.CHOICE.LiftOrderAlign

/-! In the trivial starting order the head contributes no entries.
A direct cut above the current stage is bounded by the stage itself. -/
namespace LTF.CHOICE.Syntax
open G Lift Lift.Iteration
variable {X : Type} {r : X → X → Prop} {P Q L : Poset r}
  {b g n m x y d k l pool S S' t i f levels : X}

namespace OrderCode
variable (A : OrderCode)
variable {D : Policy P} {U : Parameters X}

theorem supportRead (h : Support r t x) (v : Reads r x i n) : r i t := by
  obtain ⟨z,m,o⟩ := v
  obtain ⟨j,k,l,p⟩ := h.1 z m
  rwa [(op_unique o p).1]

theorem ofGood (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (sub : ∀ j, r j t → r j D.tail) (empty : ∀ p : P.Cond, ∀ z, ¬ r z p.val)
    (direct : ∀ i, r i t ∨ i = t → (r i D.direct ↔ Direct r S i))
    (rows : ∀ i, r i t → AlignedAt U r levels f S i)
    (h : D.Good t f x) : A.Good r S t x := by
  obtain ⟨p,m,k⟩ := h.1
  refine ⟨⟨?_,fun i l => k.2.2 i (sub i l)⟩,?_,?_⟩
  · intro z v
    rcases k.2.1 z v with u|⟨i,n,l,o⟩
    · exact (empty ⟨p,m⟩ _ u).elim
    exact ⟨i,n,(h.2.2 i n l ⟨z,v,o⟩).1,o⟩
  · intro i l n u
    exact (A.labelIff B w F (rows i l) n).mpr (h.2.2 i n (sub i l) u).2
  intro i l d
  obtain ⟨a,u,e⟩ := h.2.1 _ ((direct i l).mpr d)
  exact ⟨a,u,fun j b v => e j b (sub j v)⟩

theorem boundAt (B : Base r) (ord : Ordinal r t)
    (limits : ∀ i, r i D.direct → Limit r i)
    (direct : ∀ i, r i t ∨ i = t → (r i D.direct ↔ Direct r S i))
    (h : A.Good r S t x) (i : X) (m : r i D.direct) : Ladder.Bounded r D.tail x i := by
  have near (k : r i t ∨ i = t) : Ladder.Bounded r D.tail x i := by
    obtain ⟨a,u,e⟩ := h.2.2 i k ((direct i k).mp m)
    exact ⟨a,u,fun j b _ n v => e j b (supportRead h.1 v) n v⟩
  rcases B.compareOrd (limits i m).1 ord with e|l|g
  · exact near (.inr e)
  · exact near (.inl l)
  exact ⟨t,g,fun _ _ _ _ v => supportRead h.1 v⟩

theorem toGood (B : Base r) (w : Rich r) (F : Segment D U levels f t L)
    (ord : Ordinal r t) (sub : ∀ j, r j t → r j D.tail)
    (empty : ∀ p : P.Cond, ∀ z, ¬ r z p.val) (ne : Nonempty P.Cond)
    (limits : ∀ i, r i D.direct → Limit r i)
    (direct : ∀ i, r i t ∨ i = t → (r i D.direct ↔ Direct r S i))
    (rows : ∀ i, r i t → AlignedAt U r levels f S i)
    (h : A.Good r S t x) : D.Good t f x := by
  obtain ⟨p⟩ := ne
  refine ⟨⟨p.val,p.property,fun z m => (empty p z m).elim,?_,?_⟩,
    A.boundAt B ord limits direct h,?_⟩
  · intro z m
    obtain ⟨i,n,l,v⟩ := h.1.1 z m
    exact .inr ⟨i,n,sub i l,v⟩
  · intro i _ n m v u
    exact h.1.2 i (supportRead h.1 v) n m v u
  intro i n _ v
  have l := supportRead h.1 v
  exact ⟨l,(A.labelIff B w F (rows i l) n).mp (h.2.1 i l n v)⟩

#print axioms toGood
end OrderCode
end LTF.CHOICE.Syntax
