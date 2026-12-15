import LTF.CHOICE.LiftWindow

/-! The previously proved order calculation splits at the lower
cut. All earlier coordinates are handled by the lower comparison. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {M : Network (F.side a)} (w : Window a u)
variable (route : ∀ i : Sites r u, Route M i.val (F.previous limits w i))

noncomputable def interval (w : Window a u)
    (route : ∀ i : Sites r u, Route M i.val (F.previous limits w i)) (S : Base r) : Interval M u (F.atCut limits a) where
  side i := F.side (w.site i)
  into i := F.atCut limits (w.site i)
  onto := F.previous limits w
  chain := F.previousChain limits w
  route := route
  cuts := Classical.choose (F.toFamily.cutTable S)
  trim i := Classical.choose_spec (F.toFamily.cutTable S) (w.site i)

theorem intervalRules (S : Base r) : (F.interval limits w route S).Rules where
  value := by
    intro i x y l J C
    exact ((F.orderRead x y).mp l).2 (w.site i) C
  start := by
    intro i x y l h
    have prior := (F.prefixOrder a x y).mp l
    apply (F.prefixOrder (w.site i) x y).mpr
    refine ⟨prior.1,?_⟩
    intro j m J C
    by_cases p : r j.val a.val
    · exact prior.2 j p C
    exact h ⟨j.val,(w _).mpr ⟨j.property,p⟩⟩ m C
  finish := by
    intro x y l h
    have prior := (F.prefixOrder a x y).mp l
    apply (F.orderRead x y).mpr
    refine ⟨prior.1,?_⟩
    intro j J C
    by_cases p : r j.val a.val
    · exact prior.2 j p C
    exact h ⟨j.val,(w _).mpr ⟨j.property,p⟩⟩ C
  one := fun i x => (B.extra x).2.2 _ (w.site i).property
  swap := by
    intro i x p _ n h
    obtain ⟨m,k⟩ := (w _).mp i.property
    exact (((F.starter limits).swapped a x p).2 _ m k n).mp h

end Frame
#print axioms Frame.intervalRules
end LTF.CHOICE.Lift.Iteration.Segment
