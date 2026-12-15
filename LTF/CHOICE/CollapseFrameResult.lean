import LTF.CHOICE.CollapseFrameData

/-! Low-rank stability, smallness and the internal well-ordering
principle for the terminal model of the iteration. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

namespace Stabilizes
variable {F limits S J} (h : F.Stabilizes limits S J d)
include h

theorem tower : ∃ M, ∃ u : StageTower r (J.check S) (J.base S) d D.tail M,
    ∀ (a : Sites r D.tail) (ma : r a.val d), u.model a ma = h.model a ma := by
  obtain ⟨R,k⟩ := F.observations limits S J (S.stage d)
  refine ⟨R.entered J.mem,
    ⟨J.initial S,J.checkLimit S d h.lim,R.pure J.mem,h.model,?_,?_,h.cofinal,?_,h.hit⟩,
    fun _ _ => rfl⟩
  · exact fun a ma => (F.atIncSpec limits S J a).resident (k a) h.lim (h.small a ma) h.strong
  · intro a ma b mb l
    obtain ⟨j,_,_,eq⟩ := F.atNested limits S J l
    exact fun x => ⟨j x,eq x⟩
  intro a ma
  obtain ⟨b,mb,u,mu,l,e⟩ := h.broad a ma
  refine ⟨b,mb,(F.atContext limits S J b).check S u,
    (((F.atContext limits S J b).initial S).edge _ _).mp mu,e,?_⟩
  change J.mem (J.check S a) (F.atInc limits S J b _)
  rw [(F.atIncSpec limits S J b).check]
  exact ((J.initial S).edge _ _).mp l

theorem result : Regular J.mem (J.check S d) ∧
    ∃ M, Stages (J.base S) (J.check S d) M := by
  obtain ⟨_,u,_⟩ := h.tower
  exact ⟨u.regular,_,u.stages⟩

theorem strongAt (x : J.Universe)
    (m : J.mem x ((J.base S).stage (J.check S d))) : RegularOn J.mem x (J.check S d) := by
  obtain ⟨q,_,u⟩ := h.result
  exact u.strong q _ m

theorem segment {Z : Type} {q : Z → Z → Prop} {inc : Z → J.Universe}
    (I : Initial q J.mem inc)
    (ran : ∀ y, J.mem y ((J.base S).stage (J.check S d)) ↔ ∃ x, inc x = y)
    (x : Z) : ∃ W, WellOrdered q x W := by
  obtain ⟨m,_,u⟩ := h.result
  exact u.segmentWell m I ran x

end Stabilizes
#print axioms Stabilizes.result
#print axioms Stabilizes.segment
end LTF.CHOICE.Lift.Iteration.Segment.Frame
