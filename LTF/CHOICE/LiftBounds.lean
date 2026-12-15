import LTF.CHOICE.LiftImage

/-! Ground bounds at direct limits are applied to a relation giving
the least bound for each old condition. Coordinate counting uses a
partial function on a smaller prefix carrier. Neither argument selects
a sequence of arbitrary representatives. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {σ : Projection B C} {j : Y → Z} {r : Y}
  {I L N : Type} {J : Layout I L Z N}

namespace Layout

def BoundAt (J : Layout I L Z N) (j : Y → Z) (l : L) (p : Y) (b : I) :=
  J.limits.below l b ∧ ∀ i, J.limits.below l i → J.support (j p) i → J.limits.before i b

def First (J : Layout I L Z N) (j : Y → Z) (l : L) (p : Y) (b : I) :=
  J.BoundAt j l p b ∧ ∀ a, J.BoundAt j l p a → ¬ J.limits.before a b

end Layout

/-- The unbounded-image prohibition is restricted to internal
single-valued relations on the old forcing carrier. -/
structure Inaccessible (J : Layout I L Z N) (j : Y → Z) where
  internal : L → (Y → I → Prop) → Prop
  comparison : ∀ a b, J.limits.before a b ∨ a = b ∨ J.limits.before b a
  trans : ∀ {a b c}, J.limits.before a b → J.limits.before b c → J.limits.before a c
  condition : ∀ l p, J.limits.Bounded l (J.support (j p))
  least : ∀ l p, (∃ b, J.BoundAt j l p b) → ∃ b, J.First j l p b
  firstInternal : ∀ l, internal l (J.First j l)
  bound : ∀ l R, internal l R → (∀ p, ∃ b, R p b) →
    (∀ p a b, R p a → R p b → a = b) →
    (∀ p b, R p b → J.limits.below l b) →
    J.limits.Bounded l (fun i => ∃ p, R p i)

theorem Inaccessible.support (a : Inaccessible J j) (σ : Projection B C) (r : Y) :
    J.Admissible (images σ j r) := by
  intro l
  have all (p : Y) := a.least l p (a.condition l p)
  have unique (p : Y) (x y : I) (u : J.First j l p x) (v : J.First j l p y) : x = y := by
    rcases a.comparison x y with e|e|e
    · exact (v.2 _ u.1 e).elim
    · exact e
    exact (u.2 _ v.1 e).elim
  obtain ⟨b,t,h⟩ := a.bound l _ (a.firstInternal l) all unique (fun _ _ u => u.1.1)
  refine ⟨b,t,?_⟩
  rintro i lo ⟨s,p,⟨_,_,x,_,rfl⟩,v⟩
  obtain ⟨m,q⟩ := all x
  exact a.trans (q.1.2 _ lo v) (h m q.1.1 ⟨x,q⟩)

/-- A small label set is counted by a partial function on a prefix
carrier, with no need to extend the function outside its domain. -/
structure Prefixes (Y I : Type) where
  cut : Type
  carrier : cut → Type
  restrict : ∀ a, Y → carrier a
  above : cut → I → Prop

namespace Prefixes
variable {F : Prefixes Y I}

def labels (F : Prefixes Y I) (J : Layout I L Z N) (j : Y → Z)
    (a : F.cut) (i : I) (u : F.carrier a) (n : N) :=
  ∃ x, F.restrict a x = u ∧ J.label i (j x) = n

structure Control (F : Prefixes Y I) (J : Layout I L Z N) (j : Y → Z) where
  internal : ∀ a, (F.carrier a → N → Prop) → Prop
  empty : I → N
  decide : ∀ i, (∃ a, F.above a i) ∨ ∀ a, ¬ F.above a i
  tail : ∀ x, ∃ a, ∀ i, ¬ F.above a i → J.label i (j x) = empty i
  agree : ∀ a i, F.above a i → ∀ x y, F.restrict a x = F.restrict a y →
    J.label i (j x) = J.label i (j y)
  labelsInternal : ∀ a i, internal a (F.labels J j a i)
  collapsed : ∀ i a R, internal a R →
    (∀ u n m, R u n → R u m → n = m) →
    J.small i (fun _ n => ∃ u, R u n)

theorem Control.thin (a : Control F J j) (σ : Projection B C) (r : Y) :
    J.Thin (images σ j r) := by
  intro i
  rcases a.decide i with ⟨c,h⟩|h
  · have unique (u : F.carrier c) (n m : N) (b : F.labels J j c i u n)
        (d : F.labels J j c i u m) : n = m := by
      obtain ⟨x,f,rfl⟩ := b
      obtain ⟨y,g,rfl⟩ := d
      exact a.agree c i h x y (f.trans g.symm)
    apply J.shrink (a.collapsed i c _ (a.labelsInternal c i) unique)
    rintro t n ⟨p,⟨_,_,x,_,rfl⟩,e⟩
    exact ⟨_,x,rfl,e⟩
  apply J.shrink (J.one i (a.empty i))
  rintro t n ⟨p,⟨_,_,x,_,rfl⟩,e⟩
  obtain ⟨c,tail⟩ := a.tail x
  exact e.symm.trans (tail i (h c))

end Prefixes
#print axioms Inaccessible.support
#print axioms Prefixes.Control.thin
end LTF.CHOICE.Lift
