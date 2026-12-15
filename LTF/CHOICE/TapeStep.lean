import LTF.CHOICE.CollapseRank
import LTF.CHOICE.CollapseConditionRank
import LTF.CHOICE.TapeLift

namespace LTF.CHOICE.Collapse
open G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {k m : X → Y} {δ d U L : X} {B : Base r} {F : Base s}
  {P : LTF.CHOICE.Poset r} {Q : LTF.CHOICE.Poset s} {H : P.Cond → Prop} {K : Q.Cond → Prop}

/-- The two maps of one critical interval. The inclusion is initial,
and the other map has an internal graph on each prescribed domain. -/
structure Step (B : Base r) (F : Base s) (δ : X) (k m : X → Y) : Prop where
  initial : Initial r s k
  inclusion : Elementary r s k
  move : Elementary r s m
  low : Limit r δ
  high : Limit s (m δ)
  larger : s (k δ) (m δ)
  small : ∀ x, r x (B.stage δ) → RegularOn r x δ
  strong : ∀ x, s x (F.stage (m δ)) → RegularOn s x (m δ)
  range : ∀ y, s y (F.stage (m δ)) ↔ ∃ x, k x = y
  fixed : ∀ x, r x (B.stage δ) → m x = k x
  graph : Restricted r s k m

namespace Carries
variable (h : Carries r s k P Q)

def post (H : P.Cond → Prop) (q : Q.Cond) := ∃ p, H p ∧ h.send p = q

theorem prePost (H : P.Cond → Prop) : h.pre (h.post H) = H := by
  funext p
  apply propext
  constructor
  · rintro ⟨q,a,g⟩
    have eq : q = p := Subtype.ext (h.initial.inject _ _ (congrArg Subtype.val g))
    exact eq ▸ a
  exact fun a => ⟨p,a,rfl⟩

theorem pushGround (g : P.Ground H) (cut : ∀ w, Slice r (fun x => s (k x) w)) :
    Q.Ground (h.post H) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · obtain ⟨p,t⟩ := g.inhabited
    exact ⟨h.send p,p,t,rfl⟩
  · rintro _ q l ⟨p,t,rfl⟩
    obtain ⟨u,rfl⟩ := h.onto q
    exact ⟨u,g.up ((h.order _ _).mp l) t,rfl⟩
  · rintro _ _ ⟨p,u,rfl⟩ ⟨q,v,rfl⟩
    obtain ⟨z,w,l,j⟩ := g.directed u v
    exact ⟨h.send z,⟨z,w,rfl⟩,(h.order _ _).mpr l,(h.order _ _).mpr j⟩
  rintro a _ ⟨p,l,rfl⟩ dense
  obtain ⟨q,k',j⟩ := g.meets (cut a) l (by
    intro x mx
    obtain ⟨y,my,b⟩ := dense (h.send x) ((h.order _ _).mpr mx)
    obtain ⟨u,rfl⟩ := h.onto y
    exact ⟨u,(h.order _ _).mp my,b⟩)
  exact ⟨h.send q,⟨q,k',rfl⟩,j⟩

end Carries

namespace Step
variable (T : Step B F δ k m)
include T

theorem segment : SegmentAt r s k (m δ) :=
  ⟨T.initial,_,F.stageAt T.high.1,T.range⟩

theorem regular : Regular r δ :=
  ⟨T.low,fun _ l => T.small _ (ordinalLow B T.low.1 l)⟩

theorem fixOrd (x : X) (l : r x δ) : m x = k x :=
  T.fixed x (ordinalLow B T.low.1 l)

theorem higherContext (h : Carries r s k P Q) (C : P.Context H) :
    Q.Context (h.post H) :=
  ⟨F.rows,F.sep,h.pushGround C.gen (T.segment.cut F.toSets)⟩

#print axioms higherContext
end Step
end LTF.CHOICE.Collapse
