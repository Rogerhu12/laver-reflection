import LTF.CHOICE.CollapseObservations
import LTF.CHOICE.CollapseNetworkResult

/-! At every coordinate, take the quotient by the projected filter
and its canonical embedding into the terminal universe. -/
namespace LTF.CHOICE.Lift.Iteration.Segment.Frame
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s d : X}
  {B : Segment D A levels f t L} {N : Network P} {G : L.Cond → Prop}
  (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  (S : Base r) (J : L.Context G)

include S J in
theorem atContext (a : Sites r D.tail) :
    (F.side a).Context ((F.atCut limits a).project G) := by
  obtain ⟨_,e⟩ := F.atStored limits a
  exact ⟨S.rows,S.sep,groundProject J.gen S.sep e⟩

theorem atOver (a : Sites r D.tail) :
    ∃ j, Over (F.atContext limits S J a) S J j := by
  obtain ⟨_,e⟩ := F.atStored limits a
  exact over e _ S J

noncomputable def atInc (a : Sites r D.tail) :
    (F.atContext limits S J a).Universe → J.Universe :=
  Classical.choose (F.atOver limits S J a)

theorem atIncSpec (a : Sites r D.tail) :
    Over (F.atContext limits S J a) S J (F.atInc limits S J a) :=
  Classical.choose_spec (F.atOver limits S J a)

theorem atNested {a b : Sites r D.tail} (l : r a.val b.val) :
    ∃ j, Initial (F.atContext limits S J a).mem (F.atContext limits S J b).mem j ∧
      (∀ x, j ((F.atContext limits S J a).check S x) = (F.atContext limits S J b).check S x) ∧
      ∀ x, F.atInc limits S J b (j x) = F.atInc limits S J a x := by
  obtain ⟨_,k⟩ := F.betweenStored limits l
  exact (F.atIncSpec limits S J a).nested (F.atIncSpec limits S J b) k
    (F.betweenProject limits l G)

#print axioms atNested
end LTF.CHOICE.Lift.Iteration.Segment.Frame
