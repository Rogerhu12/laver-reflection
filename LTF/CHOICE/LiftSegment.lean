import LTF.CHOICE.LiftStages

/-! Initial segments of the computed order. The same data are
available at the terminal stage and at each intermediate cut. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

structure Segment (D : Policy P) (A : Parameters X) (levels f t : X)
    (L : Poset r) : Prop where
  sets : Sets r
  geo : Geometry D
  recipe : Prescribed D A levels D.tail D.direct
  closed : Closed r t
  last : D.Result t f L.base L.graph
  prev : ∀ i, r i t → ∃ Q : Poset r, Reports r f i Q ∧ D.Result i f Q.base Q.graph

namespace Segment
variable (B : Segment D A levels f t L)
include B

theorem cut (l : r i t) (cl : Closed r i) (d : D.Result i f Q.base Q.graph) :
    Segment D A levels f i Q :=
  ⟨B.sets,B.geo,B.recipe,cl,d,fun j m => B.prev j (B.closed i l j m)⟩

theorem good (x : L.Cond) : D.Good t f x.val := (B.last.1 _).mp x.property

theorem le (x y : L.Cond) : L.order.le x y ↔ D.Le t f x.val y.val :=
  (B.last.2.2 _ _).trans ⟨fun h => h.2.2,fun h => ⟨x.property,y.property,h⟩⟩

theorem old (x : L.Cond) : ∃ p : P.Cond, Ladder.Extra r p.val D.tail x.val := by
  obtain ⟨u,m,e⟩ := (B.good x).1
  exact ⟨⟨u,m⟩,e⟩

noncomputable def head (x : L.Cond) : P.Cond :=
  Classical.choose (B.old x)

theorem extra (x : L.Cond) : Ladder.Extra r (B.head x).val D.tail x.val :=
  Classical.choose_spec (B.old x)

theorem headEq (x : L.Cond) (p : P.Cond) (h : Ladder.Extra r p.val D.tail x.val) :
    B.head x = p := B.geo.sameHead B.sets _ _ (B.extra x) h

theorem headLe {x y : L.Cond} (l : L.order.le x y) : P.order.le (B.head x) (B.head y) := by
  obtain ⟨p,q,m,n,h,k,z⟩ := ((B.le _ _).mp l).1
  rw [B.headEq x ⟨p,m⟩ h,B.headEq y ⟨q,n⟩ k]
  exact z

theorem localOrder (x y : L.Cond) (m : r i D.tail)
    (o : Reports r f i Q)
    {z : Q.Cond} (c : Stock.Trim r i x.val z.val) :
    D.compare f i x.val y.val ↔ Stock.Extends Q z i x.val y.val :=
  B.recipe.order o c ((B.extra x).2.2 i m)

theorem trim (x : L.Cond) (m : r i D.tail) (d : D.Result i f Q.base Q.graph) :
    ∃ z : Q.Cond, Stock.Trim r i x.val z.val := by
  obtain ⟨u,h⟩ := Stock.trim B.sets i x.val
  exact ⟨⟨u,(d.1 _).mpr (B.geo.good m (B.good x) h)⟩,h⟩

theorem self (m : r t D.tail) (x : L.Cond) : Stock.Trim r t x.val x.val := by
  intro z
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  rcases (B.extra x).2.1 z h with k|⟨i,n,l,o⟩
  · exact (((B.geo.old (B.head x) t m) z).mp k).2
  exact ⟨i,n,((B.good x).2.2 i n l ⟨z,h,o⟩).1,o⟩

end Segment
#print axioms Segment.headLe
end LTF.CHOICE.Lift.Iteration
