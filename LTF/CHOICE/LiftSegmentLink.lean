import LTF.CHOICE.Scope
import LTF.CHOICE.LiftSegment

/-! Prefix replacement on any stage of the recursively defined
forcing. When the replacement strengthens the old prefix it gives
the greatest lower bound. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

theorem replaceExists (x : L.Cond) (p : P.Cond) :
    ∃ y : L.Cond, B.head y = p ∧
      ∀ i, r i D.tail → ∀ n, Reads r y.val i n ↔ Reads r x.val i n := by
  have dp : TypedPure r id (fun z => ∃ i n, r i D.tail ∧ OP r i n z) := by
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param D.tail)) (TypedPure.op (.wk .top) .top (.wk (.wk .root)))
  obtain ⟨aux,k⟩ := B.sets.sep _ dp x.val
  obtain ⟨y,h,g⟩ := joinReads B.sets.rows p.val aux
  have same (i : X) (l : r i D.tail) (n : X) :
      Reads r y i n ↔ Reads r x.val i n := by
    rw [g,or_iff_right (B.geo.apart p i l n)]
    constructor
    · rintro ⟨z,m,o⟩
      exact ⟨z,((k z).mp m).1,o⟩
    rintro ⟨z,m,o⟩
    exact ⟨z,(k z).mpr ⟨m,i,n,l,o⟩,o⟩
  have e : Ladder.Extra r p.val D.tail y := by
    refine ⟨fun z l => (h z).mpr (.inl l),?_,?_⟩
    · intro z l
      exact ((h z).mp l).imp id (fun j => ((k z).mp j).2)
    intro i l n m d w
    exact (B.extra x).2.2 _ l _ _ ((same i l n).mp d) ((same i l m).mp w)
  have c := B.good x
  have good : D.Good t f y := by
    refine ⟨⟨p.val,p.property,e⟩,?_,fun i n m w => c.2.2 i n m ((same i m n).mp w)⟩
    intro b l
    obtain ⟨v,j,u⟩ := c.2.1 b l
    exact ⟨v,j,fun i h m n w => u i h m n ((same i m n).mp w)⟩
  let z : L.Cond := ⟨y,(B.last.1 _).mpr good⟩
  exact ⟨z,B.headEq z p e,same⟩

noncomputable def swap (x : L.Cond) (p : P.Cond) : L.Cond :=
  Classical.choose (B.replaceExists x p)

theorem swapped (x : L.Cond) (p : P.Cond) :
    B.head (B.swap x p) = p ∧
      ∀ i, r i D.tail → ∀ n, Reads r (B.swap x p).val i n ↔ Reads r x.val i n :=
  Classical.choose_spec (B.replaceExists x p)

theorem makeLe (x y : L.Cond) (b : P.order.le (B.head x) (B.head y))
    (h : ∀ i, r i D.tail → r i t → D.compare f i x.val y.val) :
    L.order.le x y :=
  (B.le x y).mpr ⟨⟨_,_,(B.head x).property,(B.head y).property,B.extra x,B.extra y,b⟩,h⟩

theorem strengthen {x : L.Cond} {p : P.Cond} (l : P.order.le p (B.head x)) :
    L.order.le (B.swap x p) x := by
  apply B.makeLe (B.swap x p) x (by rwa [(B.swapped x p).1])
  intro j m h
  obtain ⟨Q,o,d⟩ := B.prev j h
  obtain ⟨z,k⟩ := B.trim (Q := Q) (B.swap x p) m d
  apply (B.localOrder (B.swap x p) x m o (z := z) k).mpr
  intro H C hp n e v g
  exact ⟨n,((B.swapped x p).2 _ m _).mpr e,g⟩

theorem greatest {x y : L.Cond} {p : P.Cond} (l : L.order.le y x)
    (c : P.order.le (B.head y) p) : L.order.le y (B.swap x p) := by
  apply B.makeLe y (B.swap x p) (by rwa [(B.swapped x p).1])
  intro j m h
  obtain ⟨Q,o,d⟩ := B.prev j h
  obtain ⟨z,k⟩ := B.trim (Q := Q) y m d
  have e := (B.localOrder y x m o (z := z) k).mp (((B.le _ _).mp l).2 j m h)
  apply (B.localOrder y (B.swap x p) m o (z := z) k).mpr
  intro H C hp n a v g
  exact e C hp n (((B.swapped x p).2 _ m _).mp a) v g

noncomputable def link : Projection P.order L.order where
  down := B.head
  splice := B.swap
  mono := B.headLe
  cut := fun {x p} _ => (B.swapped x p).1
  strengthen := B.strengthen
  glb := fun _ m l => B.greatest m l

end Segment
#print axioms Segment.link
end LTF.CHOICE.Lift.Iteration
