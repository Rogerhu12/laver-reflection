import LTF.CHOICE.LiftSampleBound

/-! A family of simultaneous cuts between a lower and upper stage,
including the lower stage itself. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {N : Network P} {W : Samples π μ} {u : X} {q t x y : L.Cond}

structure Interval (N : Network P) (u : X) (π : Projection P.order L.order) where
  side : Sites r u → Poset r
  into : ∀ i, Projection (side i).order L.order
  onto : ∀ i, Projection P.order (side i).order
  chain : ∀ i x, (onto i).down ((into i).down x) = π.down x
  route : ∀ i, Route N i.val (onto i)
  cuts : X
  trim : ∀ i (x : L.Cond) y,
    (∃ g, Reads r cuts i.val g ∧ Reads r g x.val y) ↔ ((into i).down x).val = y

namespace Interval
variable (F : Interval N u π) {i : Sites r u}

def Compare (W : Samples π μ) (q : L.Cond) (i : Sites r u) :=
  ∀ t x, L.order.le t q → W.Select (π.down t) x →
    (F.side i).order.le ((F.into i).down t) ((F.into i).down x)

def Contains (i : Sites r u) (x y : L.Cond) :=
  ∀ {J : (F.side i).Cond → Prop} (C : (F.side i).Context J),
    J ((F.into i).down x) → ∀ n, Reads r y.val i.val n →
    ∀ z, C.mem z (C.eval n) → ∃ m, Reads r x.val i.val m ∧ C.mem z (C.eval m)

structure Rules : Prop where
  value : ∀ i x y, L.order.le x y → F.Contains i x y
  start : ∀ (i : Sites r u) x y, P.order.le (π.down x) (π.down y) →
    (∀ j : Sites r u, r j.val i.val → F.Contains j x y) →
    (F.side i).order.le ((F.into i).down x) ((F.into i).down y)
  finish : ∀ x y, P.order.le (π.down x) (π.down y) →
    (∀ j, F.Contains j x y) → L.order.le x y
  one : ∀ (i : Sites r u) (x : L.Cond) n m,
    Reads r x.val i.val n → Reads r x.val i.val m → n = m
  swap : ∀ (i : Sites r u) (x : L.Cond) s, P.order.le s (π.down x) →
    ∀ n, Reads r (π.splice x s).val i.val n → Reads r x.val i.val n

structure Slot (S : Base r) (A : Parameters X) (μ : X) (i : Sites r u) where
  d : X
  k : X
  w : X
  level : X
  params : Params A r i.val d k w
  regular : ∀ {J : (F.side i).Cond → Prop} (C : (F.side i).Context J),
    Regular C.mem (C.eval d)
  large : ∀ {J : (F.side i).Cond → Prop} (C : (F.side i).Context J),
    C.mem (C.check S μ) (C.eval d)
  legal : ∀ {J : (F.side i).Cond → Prop} (C : (F.side i).Context J) (x : L.Cond) n,
    Reads r x.val i.val n → Condition C.mem (C.eval d) (C.eval k) (C.eval w) (C.eval n)

end Interval
end LTF.CHOICE.Lift
