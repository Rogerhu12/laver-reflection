import LTF.CHOICE.LiftProjection

/-! Coordinates of a tail are evaluated below prefix conditions.
No generic filter is needed. At a limit the order is determined by
all earlier coordinate comparisons, including the base comparison. -/
namespace LTF.CHOICE.Lift
variable {X Y Z : Type} {A : Order X} {B : Order Y} {C : Order Z}

variable {I K V : Type} {π : Projection A B}

/-- Only the predicates internal to the ordinal model are required
to support induction. In particular the external order may be ill-founded. -/
structure Index (I : Type) where
  earlier : I → I → Prop
  internal : (I → Prop) → Prop
  inductionOn : ∀ F, internal F → (∀ i, (∀ j, earlier j i → F j) → F i) → ∀ i, F i

/-- `cell i t p x y` means the prefix of t at i forces the coordinate
name of p to have value y at x. The first argument of each order is
the stronger condition. -/
structure Tail (π : Projection A B) (I K V : Type) where
  index : Index I
  pre : I → Order Y
  cell : I → Y → Y → K → V → Prop
  mono : ∀ {i t u p x y}, (pre i).le u t → cell i t p x y → cell i u p x y
  single : ∀ {i t p x y z}, cell i t p x y → cell i t p x z → y = z
  tailEq : ∀ {i t p s x y}, A.le s (π.down p) →
    (cell i t (π.splice p s) x y ↔ cell i t p x y)
  proj : ∀ {i p q}, (pre i).le p q → A.le (π.down p) (π.down q)
  weaken : ∀ i, ∀ {p q}, B.le p q → (pre i).le p q
  initial : ∀ {i p q}, (pre i).le p q ↔ A.le (π.down p) (π.down q) ∧
    ∀ j, index.earlier j i → ∀ t, (pre j).le t p →
      ∀ x y, cell j t q x y → cell j t p x y
  whole : ∀ {p q}, B.le p q ↔ A.le (π.down p) (π.down q) ∧
    ∀ i t, (pre i).le t p → ∀ x y, cell i t q x y → cell i t p x y

namespace Tail
variable (T : Tail π I K V) {i : I} {p q t : Y} {s : X}

theorem preSplice (a : A.le s (π.down p)) (b : (T.pre i).le t p)
    (d : A.le (π.down t) s) : (T.pre i).le t (π.splice p s) := by
  have l : A.le (π.down t) (π.down (π.splice p s)) := by rw [π.cut a]; exact d
  have m := (T.initial.mp b).2
  refine T.initial.mpr ⟨l,?_⟩
  intro j h u v x y z
  exact m j h u v x y ((T.tailEq a).mp z)

def cutAt (i : I) : Projection A (T.pre i) where
  down := π.down
  splice := π.splice
  mono := T.proj
  cut := π.cut
  strengthen := fun a => T.weaken i (π.strengthen a)
  glb := T.preSplice

end Tail

/-- A possible member of a name is recorded only under a condition
that also extends the member's projection and the fixed base r. -/
structure Name (π : Projection A B) (r : X) where
  holds : X → Y → Prop
  base : ∀ {s p}, holds s p → A.le s r
  below : ∀ {s p}, holds s p → A.le s (π.down p)
  mono : ∀ {s t p}, A.le t s → holds s p → holds t p

namespace Name
variable {r : X} (D : Name π r)

def Directed : Prop :=
  ∀ s p q, D.holds s p → D.holds s q →
    A.DenseBelow s fun t => ∃ u, D.holds t u ∧
      B.le (π.splice u t) p ∧ B.le (π.splice u t) q

def eval (H : X → Prop) (p : Y) : Prop := ∃ s, H s ∧ D.holds s p

def Bound (q : Y) : Prop :=
  π.down q = r ∧ ∀ s p, D.holds s p → B.le (π.splice q s) p

theorem Bound.quotient {D : Name π r} {q : Y} (a : D.Bound q)
    {H : X → Prop} {p : Y} (m : D.eval H p) : π.Quot H q p := by
  obtain ⟨s,t,h⟩ := m
  exact ⟨s,t,by rw [a.1]; exact D.base h,D.below h,a.2 s p h⟩

theorem Bound.includeAt {D : Name π r} {q : Y} (a : D.Bound q)
    {G : Y → Prop} (h : Filter B G) (g : G q) {p : Y}
    (m : D.eval (fun s => ∃ t, G t ∧ A.le (π.down t) s) p) : G p := by
  obtain ⟨s,⟨t,l,d⟩,f⟩ := m
  obtain ⟨u,e,x,y⟩ := h.meet g l
  have z : A.le s (π.down q) := by rw [a.1]; exact D.base f
  exact h.up (B.trans (π.glb z x (A.trans (π.mono y) d)) (a.2 s p f)) e

end Name
#print axioms Tail.preSplice
#print axioms Name.Bound.includeAt
end LTF.CHOICE.Lift
