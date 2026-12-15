import LTF.CHOICE.CollapseRegular
import LTF.CHOICE.LiftProgram

/-! Ground supports at a direct cut.  A possible condition is
indexed by a deciding prefix and a member of the short ordinal.
No enumeration of all the possibilities is needed. -/
namespace LTF.CHOICE.Collapse
open LTF.G LTF.CHOICE.Lift
variable {X Y Z I L N K V : Type} {r : X → X → Prop}
  {A : Order Z} {B : Order Y} {π : Projection A B} {base : Z}
  {J : Layout I L Y N} {D : Name π base} {l : L}

def Footprint (J : Layout I L Y N) (l : L) (code : I → X)
    (decides : X → Y → Prop) (a x : X) :=
  ∃ p i, decides a p ∧ J.limits.below l i ∧ J.support p i ∧ code i = x

/-- The rank hypothesis at ρ is used only on the ground set of
decision indices. The relation of supports must be a pure formula. -/
structure Decisions (r : X → X → Prop) (J : Layout I L Y N) (D : Name π base)
    (l : L) where
  cut : X
  indices : X
  code : I → X
  decides : X → Y → Prop
  limit : Limit r cut
  inaccessible : RegularOn r indices cut
  defined : Formula r (Footprint J l code decides)
  unique : ∀ a, r a indices → ∀ p q, decides a p → decides a q → p = q
  cover : ∀ s p, D.holds s p → ∃ a, r a indices ∧ decides a p
  low : ∀ i, J.limits.below l i → r (code i) cut
  reach : ∀ x, r x cut → ∃ i, J.limits.below l i ∧ (code i = x ∨ r x (code i))
  order : ∀ i j, J.limits.below l i → J.limits.below l j →
    (J.limits.before i j ↔ r (code i) (code j))
  support : ∀ a, r a indices → ∀ p, decides a p → J.limits.Bounded l (J.support p)

theorem Decisions.bounded (g : Decisions r J D l) (S : Sets r) :
    J.limits.Bounded l (J.Active D) := by
  have small : ∀ a, r a g.indices →
      ∃ b, r b g.cut ∧ Bounds r (Footprint J l g.code g.decides) a b := by
    intro a ma
    by_cases h : ∃ p, g.decides a p
    · obtain ⟨p,m⟩ := h
      obtain ⟨j,mj,upper⟩ := g.support a ma p m
      refine ⟨g.code j,g.low j mj,?_⟩
      rintro _ ⟨q,i,d,mi,act,rfl⟩
      rw [g.unique a ma q p d m] at act
      exact (g.order i j mi mj).mp (upper i mi act)
    have nonempty : ∃ b, r b g.cut := by
      apply Classical.byContradiction
      exact fun no => g.limit.2.1 (fun b e => no ⟨b,e⟩)
    obtain ⟨b,mb⟩ := nonempty
    refine ⟨b,mb,?_⟩
    rintro _ ⟨p,_,d,_⟩
    exact (h ⟨p,d⟩).elim
  obtain ⟨b,mb,uniform⟩ := g.inaccessible.sections S g.limit.1 g.defined small
  obtain ⟨j,mj,ej⟩ := g.reach b mb
  refine ⟨j,mj,?_⟩
  rintro i mi ⟨s,p,h,act⟩
  obtain ⟨a,ma,decision⟩ := g.cover s p h
  apply (g.order i j mi mj).mpr
  have low := uniform a ma (g.code i) ⟨p,i,decision,mi,act,rfl⟩
  rcases ej with eq|less
  · rwa [eq]
  exact g.limit.1.2.1 _ (g.low j mj) b less _ low

theorem admissible (S : Sets r) (g : ∀ l, Nonempty (Decisions r J D l)) :
    J.Admissible D := by
  intro l
  obtain ⟨data⟩ := g l
  exact data.bounded S

theorem tailBound {T : Tail π I K V} (S : Sets r)
    (g : ∀ l, Nonempty (Decisions r J D l))
    (directed : D.Directed) (program : Program T J D) (thin : J.Thin D)
    (internal : ∀ q, T.index.internal (T.Extend D q)) : ∃ q, D.Bound q :=
  unionExists directed program (admissible S g) thin internal

#print axioms tailBound
end LTF.CHOICE.Collapse
