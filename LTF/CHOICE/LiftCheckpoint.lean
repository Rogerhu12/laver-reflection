import LTF.CHOICE.LiftRegularLimit
import LTF.CHOICE.CollapseSmall

/-! A successor prefix has a ground ordinal as its new regular
height. Its own DC and regularity hypotheses refer only to that
prefix extension. -/
namespace LTF.CHOICE.Lift.Iteration.Segment
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {D : Policy P} {A : Parameters X} {levels f t s u μ : X}
  {B : Segment D A levels f t L} {N : Network P} {S : Base r}
  {a b : Sites r D.tail}
namespace Frame
open Collapse
variable {F : B.Frame N s} {d γ : X} {G : L.Cond → Prop}

structure Checkpoint (F : B.Frame N s) (S : Base r) (a : Sites r D.tail) (d : X) : Prop where
  ord : Ordinal r d
  bounds : ∀ μ, r μ d → F.Bounds S a μ
  step : ∀ {H : (F.side a).Cond → Prop} (C : (F.side a).Context H),
    Regular C.mem (C.check S d) ∧ BelowDC C.mem (C.check S d)

namespace Checkpoint
variable (h : F.Checkpoint S a d) (limits : ∀ c, r c D.direct → Limit r c) (J : L.Context G)
include h limits

theorem terminal : Regular J.mem (J.check S d) ∧ BelowDC J.mem (J.check S d) := by
  obtain ⟨c,m⟩ := F.atStored limits a
  let C : (F.side a).Context ((F.atCut limits a).project G) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep m⟩
  obtain ⟨i,e⟩ := over m C S J
  exact F.preserves limits h.bounds e h.ord (h.step C).1 (h.step C).2

theorem direct (lim : Limit r γ) (dir : r γ D.direct) (low : r a.val γ) (l : r μ d) :
    RegularOn J.mem (J.check S μ) (J.check S γ) := by
  obtain ⟨c,m⟩ := F.atStored limits a
  let C : (F.side a).Context ((F.atCut limits a).project G) :=
    ⟨S.rows,S.sep,groundProject J.gen S.sep m⟩
  obtain ⟨i,e⟩ := over m C S J
  have old := F.recover limits h.bounds e h.ord (h.step C).2
  obtain ⟨p,q⟩ := (h.bounds μ l).reg γ dir low
  have bnd := C.preserveCheckOn S lim p q
  rw [← e.check μ,← e.check γ]
  intro w k
  obtain ⟨v,n,rfl⟩ := old _ (((C.initial S).edge _ _).mp l) _ w k
  obtain ⟨b,mb,u⟩ := bnd v n
  refine ⟨_,(e.initial.edge _ _).mp mb,?_⟩
  intro z x y
  obtain ⟨j,t,_,rfl,o⟩ := oldEntry e.initial y
  exact (e.initial.edge _ _).mp (u j t o)

end Checkpoint
end Frame
#print axioms Frame.Checkpoint.terminal
#print axioms Frame.Checkpoint.direct
end LTF.CHOICE.Lift.Iteration.Segment
