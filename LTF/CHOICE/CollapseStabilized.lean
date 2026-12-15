import LTF.CHOICE.CollapseRoundResult
import LTF.CHOICE.LiftWindowEnd
import LTF.TOP3.Separator

/-! Endpoints for the arithmetic readback on the rank segment. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

theorem shortAt {a : Sites r D.tail} {u : X}
    (h : ∀ μ, r μ u → F.Bounds S a μ)
    (ord : Ordinal r u) (dc : BelowDC (F.atContext limits S J a).mem
      ((F.atContext limits S J a).check S u)) :
    F.ShortAt limits S J a u :=
  F.recover limits h (F.atIncSpec limits S J a) ord dc

open LTF.TOP3.Separator

variable {F limits S J}

theorem Stabilizes.well (h : F.Stabilizes limits S J d)
    (x : Obj J.mem ((J.base S).stage (J.check S d))) :
    ∃ W, WellOrdered (Inside J.mem ((J.base S).stage (J.check S d))) x W := by
  let U := (J.base S).stage (J.check S d)
  have I : Initial (Inside J.mem U) J.mem Subtype.val := by
    refine ⟨fun _ _ e => Subtype.ext e,fun _ _ => Iff.rfl,?_⟩
    intro y z m
    have cl := (J.base S).stageClosed (J.checkOrdinal S d h.lim.1)
    exact ⟨⟨z,cl _ y.property _ m⟩,rfl⟩
  refine h.segment I ?_ x
  intro y
  constructor
  · exact fun m => ⟨⟨y,m⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact z.property

#print axioms shortAt
#print axioms Stabilizes.well
end LTF.CHOICE.Lift.Iteration.Segment.Frame
