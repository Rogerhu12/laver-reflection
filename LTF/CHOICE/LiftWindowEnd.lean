import LTF.CHOICE.LiftWindowClose

/-! Consequences of tail closure for a prefix cut and the common
terminal extension. The map may be any of the evaluation embeddings
with the specified action on checked sets. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}

namespace Frame
variable (F : B.Frame N s) (limits : ∀ c, r c D.direct → Limit r c)
  {G : L.Cond → Prop} {C : (F.side a).Context ((F.atCut limits a).project G)}
  {J : L.Context G} {i : C.Universe → J.Universe} {d : X}

theorem recover (h : ∀ μ, r μ d → F.Bounds S a μ) (e : Over C S J i)
    (ord : Ordinal r d) (dc : Collapse.BelowDC C.mem (C.check S d)) :
    Collapse.Recovers C.mem J.mem i (C.check S d) := by
  obtain ⟨c,m⟩ := F.atStored limits a
  obtain ⟨R⟩ := residual m C S
  exact R.recovers m e (C.checkOrdinal S d ord) dc (F.quotientClosed limits ord h R)

theorem preserves (h : ∀ μ, r μ d → F.Bounds S a μ) (e : Over C S J i)
    (ord : Ordinal r d) (reg : Collapse.Regular C.mem (C.check S d))
    (dc : Collapse.BelowDC C.mem (C.check S d)) :
    Collapse.Regular J.mem (J.check S d) ∧ Collapse.BelowDC J.mem (J.check S d) := by
  obtain ⟨c,m⟩ := F.atStored limits a
  obtain ⟨R⟩ := residual m C S
  have cl := F.quotientClosed limits ord h R
  rw [← e.check d]
  exact ⟨R.regular m e reg dc cl,R.below m e reg.limit.1 dc cl⟩

end Frame
#print axioms Frame.recover
#print axioms Frame.preserves
end LTF.CHOICE.Lift.Iteration.Segment
