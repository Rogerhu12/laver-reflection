import LTF.CHOICE.CollapseFrameResult

/-! If the inaccessible is a proper cut of the iteration, the initial
map from the corresponding quotient is onto the terminal rank stage. -/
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

theorem terminal {Z : Type} {q : Z → Z → Prop} {inc : Z → J.Universe}
    (U : Base q) (I : Initial q J.mem inc) {δ : Z}
    (ord : Ordinal q δ) (eq : inc δ = J.check S d)
    (old : ∀ a : Sites r D.tail, r a.val d → ∀ x, ∃ y, inc y = F.atInc limits S J a x) :
    inc (U.stage δ) = (J.base S).stage (J.check S d) := by
  obtain ⟨_,u,k⟩ := h.tower
  apply u.terminal U I ord eq
  intro a ma
  rw [k a ma]
  exact old a ma

theorem atEndpoint (m : r d D.tail) :
    F.atInc limits S J ⟨d,m⟩
      (((F.atContext limits S J ⟨d,m⟩).base S).stage
        ((F.atContext limits S J ⟨d,m⟩).check S d)) =
      (J.base S).stage (J.check S d) := by
  let b : Sites r D.tail := ⟨d,m⟩
  have k := F.atIncSpec limits S J b
  apply h.terminal ((F.atContext limits S J b).base S) k.initial ((F.atContext limits S J b).checkOrdinal S d h.lim.1) (k.check d)
  intro a ma
  obtain ⟨j,_,_,e⟩ := F.atNested limits S J (a := a) (b := b) ma
  exact fun x => ⟨j x,e x⟩

end Stabilizes
#print axioms Stabilizes.atEndpoint
end LTF.CHOICE.Lift.Iteration.Segment.Frame
