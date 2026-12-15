import LTF.CHOICE.LiftAscent

/-! Lift a lower square along the order constructed by ground recursion.
Only the size and regularity inputs and the equations for the action
on smaller prefixes are needed from the critical-cut argument. -/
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

structure Site (S : Base r) (β : X) (i : Sites r D.tail) where
  size : X
  keys : X
  allowed : X
  level : X
  params : Params A r i.val size keys allowed
  levelsAt : ∀ u, Reads r levels i.val u ↔ u = level
  regular : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    Regular C.mem (C.eval size)
  large : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    ∀ x, r x β → C.mem (C.check S x) (C.eval size)

variable {β : X}

def entry (i : Sites r D.tail) (g : F.Site S β i) :
    (F.ladder S ord image).Entry S A β i where
  d := g.size
  k := g.keys
  w := g.allowed
  level := g.level
  params := g.params
  regular := g.regular
  large := g.large
  legal := by
    intro H C y _ n h
    exact ((B.recipe.label (F.reports i) g.params g.levelsAt).mp
      ((B.good y).2.2 _ _ i.property h).2).2 C

theorem lift {Y : Type} {R : Order Y} {π : Projection R P.order} {φ : Y → P.Cond}
    (sq : Square π B.link φ j) {p : P.Cond} (h : Aligned π φ p)
    (reg : ∀ b, r b D.direct → RegularOn r P.base b)
    (dir : (F.ladder S ord image).Direct S β) (sites : ∀ i, F.Site S β i) :
    ∃ q : L.Cond, B.link.down q = p ∧ Aligned B.link j q := by
  let c := fun i => dir.coordinate (F.entry S ord image i (sites i))
  have lv (i : Sites r D.tail) (x : X) : Reads r levels i.val x ↔ x = (c i).level :=
    (sites i).levelsAt x
  exact (F.ladder S ord image).lift (F.admitAt S ord image c lv reg)
    (F.rules S ord image) sq h

end Frame
end Segment
#print axioms Segment.Frame.lift
end LTF.CHOICE.Lift.Iteration
