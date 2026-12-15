import LTF.CHOICE.LiftCheckAt

/-! A family of initial segments on the carrier constructed by
separation. Its old prefix is uniquely determined by the graph. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

theorem extraSame (e : Apart r x tail)
    (h : Ladder.Extra r y tail z) (k : Ladder.Extra r x tail z) :
    ∀ a, r a x → r a y := by
  intro a m
  rcases h.2.1 _ (k.1 a m) with l|⟨i,n,b,o⟩
  · exact l
  exact (e i b n ⟨a,m,o⟩).elim

abbrev Point (r : X → X → Prop) (a : X) := {x : X // r x a}

structure Family (D : Network P) (tail direct f a : X) where
  sets : Sets r
  apart : ∀ p : P.Cond, Apart r p.val tail
  carrier : ∀ x, r x a ↔ Candidate P tail direct f x
  side : Sites r tail → Poset r
  base : ∀ (i : Sites r tail) b, Reads r D.bases i.val b ↔ b = (side i).base
  order : ∀ (i : Sites r tail) g, Reads r D.orders i.val g ↔ g = (side i).graph
  restrict : ∀ i : Sites r tail, ∀ x : Point r a, ∃ p : (side i).Cond, Trim r i.val x.val p.val

namespace Family
variable (F : Family D tail direct f a)

include F in
theorem old (x : Point r a) : ∃ p : P.Cond, Ladder.Extra r p.val tail x.val := by
  obtain ⟨p,h,m⟩ := ((F.carrier _).mp x.property).1
  exact ⟨⟨p,h⟩,m⟩

noncomputable def head (x : Point r a) : P.Cond := Classical.choose (F.old x)

theorem extra (x : Point r a) : Ladder.Extra r (F.head x).val tail x.val :=
  Classical.choose_spec (F.old x)

theorem unique (x : Point r a) (p : P.Cond) (h : Ladder.Extra r p.val tail x.val) :
    F.head x = p := by
  apply Subtype.ext
  exact F.sets.ext _ _ fun z => ⟨extraSame (F.apart (F.head x)) h (F.extra x) z,
    extraSame (F.apart p) (F.extra x) h z⟩

noncomputable def cut (i : Sites r tail) (x : Point r a) : (F.side i).Cond :=
  Classical.choose (F.restrict i x)

theorem trimmed (i : Sites r tail) (x : Point r a) : Trim r i.val x.val (F.cut i x).val :=
  Classical.choose_spec (F.restrict i x)

def Local (i : Sites r tail) (x y : Point r a) :=
  Extends (F.side i) (F.cut i x) i.val x.val y.val

def Le (x y : Point r a) :=
  P.order.le (F.head x) (F.head y) ∧ ∀ i, F.Local i x y

def Earlier :=
  ∀ (i : Sites r tail) x y, P.order.le (F.head x) (F.head y) →
    (∀ k : Sites r tail, r k.val i.val → F.Local k x y) →
      (F.side i).order.le (F.cut i x) (F.cut i y)

theorem refl (x : Point r a) : F.Le x x := by
  refine ⟨P.order.refl _,?_⟩
  intro i H C hp n h z m
  exact ⟨n,h,m⟩

theorem trans (h : F.Earlier) {x y z : Point r a} (l : F.Le x y) (k : F.Le y z) :
    F.Le x z := by
  refine ⟨P.order.trans l.1 k.1,?_⟩
  intro i H C hp n b w e
  have le := h i x y l.1 (fun j _ => l.2 j)
  obtain ⟨m,g,u⟩ := k.2 i C (C.gen.up le hp) n b w e
  exact l.2 i C hp m g w u

end Family
end Stock
#print axioms Stock.Family.trans
end LTF.CHOICE.Lift
