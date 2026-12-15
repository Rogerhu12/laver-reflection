import LTF.CHOICE.LiftPrescribe

/-! The carrier equations are hereditary under initial-segment cuts.
Here the ground membership relation, rather than an outside well-order,
controls the nesting of the cuts. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P}

structure Geometry (D : Policy P) : Prop where
  old : ∀ (p : P.Cond) j, r j D.tail → Stock.Trim r j p.val p.val
  apart : ∀ p : P.Cond, Apart r p.val D.tail

namespace Geometry
variable (G : Geometry D)
include G

theorem extra (p : P.Cond) (m : r k D.tail) (h : Ladder.Extra r p.val D.tail x)
    (c : Stock.Trim r k x u) : Ladder.Extra r p.val D.tail u := by
  refine ⟨?_,?_,?_⟩
  · intro z b
    exact (c z).mpr ⟨h.1 z b,(((G.old p k m) z).mp b).2⟩
  · intro z b
    exact h.2.1 z (((c z).mp b).1)
  intro j l a b i' k'
  exact h.2.2 j l a b (c.read.mp i').2 (c.read.mp k').2

theorem good (m : r k D.tail) (h : D.Good i f x) (c : Stock.Trim r k x u) :
    D.Good k f u := by
  obtain ⟨⟨p,a,e⟩,b,l⟩ := h
  refine ⟨⟨p,a,G.extra ⟨p,a⟩ m e c⟩,?_,?_⟩
  · intro z j
    obtain ⟨t,v,w⟩ := b z j
    exact ⟨t,v,fun x r' y n k' => w x r' y n (c.read.mp k').2⟩
  intro j n a' t
  exact ⟨(c.read.mp t).1,(l j n a' (c.read.mp t).2).2⟩

theorem sameHead (S : Sets r) (p q : P.Cond) (a : Ladder.Extra r p.val D.tail x)
    (b : Ladder.Extra r q.val D.tail x) : p = q :=
  Subtype.ext (S.ext _ _ fun z => ⟨Stock.extraSame (G.apart p) b a z,
    Stock.extraSame (G.apart q) a b z⟩)

end Geometry

theorem restrictLe (G : Geometry D) (d : Hereditary D) (ord : Closed r k)
    (cl : Closed r i) (l : r k i) (m : r k D.tail)
    (cx : Stock.Trim r k x u) (cy : Stock.Trim r k y v)
    (h : D.Le i f x y) : D.Le k f u v := by
  obtain ⟨⟨p,q,a,b,e,j,z⟩,s⟩ := h
  refine ⟨⟨p,q,a,b,G.extra ⟨p,a⟩ m e cx,G.extra ⟨q,b⟩ m j cy,z⟩,?_⟩
  intro t w k'
  exact d (ord t k') k' cx cy (s t w (cl k l t k'))

#print axioms restrictLe
end LTF.CHOICE.Lift.Iteration
