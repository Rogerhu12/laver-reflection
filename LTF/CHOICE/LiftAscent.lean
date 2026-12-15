import LTF.CHOICE.LiftFrameOrder

/-! A ladder on the computed forcing. The projections are the
restriction and replacement operations proved above. The admission
rule is now a theorem about the computed carrier. -/
namespace LTF.CHOICE.Lift.Iteration
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {P : Poset r}
  {i k p a t b c v f u x y z g n : X}

variable {D : Policy P} {A : Parameters X} {levels tail direct : X}
  {L Q : Poset r}

namespace Segment
variable (B : Segment D A levels f t L)

variable {B} {N : Network P} {s : X}

namespace Frame
variable (F : B.Frame N s)

variable (S : Base r) (ord : ∀ b, r b D.direct → Ordinal r b)
  {j : P.Cond → L.Cond} (image : ∀ (p : P.Cond) y, Reads r N.image p.val y ↔ (j p).val = y)

noncomputable def ladder : Ladder N D.tail B.link j where
  side := F.side
  into i := (F.initial ord).upper i L.graph F.orderRead
  onto i := (F.rest i).link
  chain i x := (F.chain i x).trans (F.head x)
  route i := F.view.route i _ (F.rest i) (F.all _ i.property) (F.reports i)
  bottom := Classical.choose B.heads
  store := (Classical.choose_spec B.heads).1
  cuts := Classical.choose (F.toFamily.cutTable S)
  trim := Classical.choose_spec (F.toFamily.cutTable S)
  image := image

theorem rules : (F.ladder S ord image).Rules where
  value := fun i x y l => ((F.orderRead x y).mp l).2 i
  start := by
    intro i x y l h
    exact (F.prefixOrder i x y).mpr ⟨by rw [F.head,F.head]; exact l,h⟩
  finish := by
    intro x y l h
    exact (F.orderRead x y).mpr ⟨by rw [F.head,F.head]; exact l,h⟩

theorem admitAt (c : ∀ i, (F.ladder S ord image).Coordinate S A i)
    (lv : ∀ (i : Sites r D.tail) x, Reads r levels i.val x ↔ x = (c i).level)
    (reg : ∀ b, r b D.direct → RegularOn r P.base b) :
    (F.ladder S ord image).Admission c (fun b => r b D.direct) := by
  have slot := F.view.slots F.ord F.all
  have data (i : Sites r D.tail) :
      Stock.Data N A levels i.val (F.side i) (c i).d (c i).k (c i).w (c i).level :=
    ⟨F.base i,F.order i,(c i).params,lv i⟩
  refine ⟨B.geo.apart,fun b l => ⟨ord _ l,reg _ l⟩,?_,?_,?_⟩
  · exact fun b l t => (B.good t).2.1 b l
  · intro x i n l
    exact ((slot i.property (data i) n).mp
      ((F.view.pool _ _ i.property).mpr ((B.good x).2.2 _ _ i.property l).2)).1
  intro p y e b l v
  have good : D.Good t f y := by
    refine ⟨⟨p.val,p.property,e⟩,b,?_⟩
    intro i n u k
    exact ⟨F.all _ u,(F.view.pool _ _ u).mp
      ((slot u (data ⟨i,u⟩) n).mpr ⟨l ⟨i,u⟩ n k,v ⟨i,u⟩ n k⟩)⟩
  let x : L.Cond := ⟨y,(B.last.1 _).mpr good⟩
  exact ⟨x,rfl,B.headEq x p e⟩

end Frame
end Segment
#print axioms Segment.Frame.admitAt
end LTF.CHOICE.Lift.Iteration
