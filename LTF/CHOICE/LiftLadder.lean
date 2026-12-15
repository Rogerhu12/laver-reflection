import LTF.CHOICE.LiftGround
import LTF.CHOICE.LiftTokens

/-! Coordinates of a ground iteration. A prefix is again a set forcing.
Tests of the order at an earlier coordinate use the quotient by a
ground generic containing the proposed stronger prefix. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L Q : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

abbrev Sites (r : X → X → Prop) (tail : X) := { i : X // r i tail }

structure Ladder (D : Network P) (tail : X) (σ : Projection P.order L.order)
    (j : P.Cond → L.Cond) where
  side : Sites r tail → Poset r
  into : ∀ i, Projection (side i).order L.order
  onto : ∀ i, Projection P.order (side i).order
  chain : ∀ i t, (onto i).down ((into i).down t) = σ.down t
  route : ∀ i, Route D i.val (onto i)
  bottom : X
  store : Stored σ bottom
  cuts : X
  trim : ∀ i (t : L.Cond) x,
    (∃ g, Reads r cuts i.val g ∧ Reads r g t.val x) ↔ ((into i).down t).val = x
  image : ∀ (p : P.Cond) y, Reads r D.image p.val y ↔ (j p).val = y

namespace Ladder
variable (F : Ladder D tail σ j) (i : Sites r tail) {q t : L.Cond}

/-- The two lower tests use the old condition and the restriction
of its image. They are tests of the entire old prefix. -/
def Requires (σ : Projection P.order L.order) (j : P.Cond → L.Cond)
    (q t : L.Cond) (p : P.Cond) :=
  L.order.le t q ∧ P.order.le (σ.down t) p ∧ P.order.le (σ.down t) (σ.down (j p))

def Compare (q : L.Cond) (i : Sites r tail) :=
  ∀ t p, Requires σ j q t p →
    (F.side i).order.le ((F.into i).down t) ((F.into i).down (j p))

def Contains (i : Sites r tail) (t y : L.Cond) :=
  ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    H ((F.into i).down t) → ∀ n, Reads r y.val i.val n →
    ∀ x, C.mem x (C.eval n) → ∃ m, Reads r t.val i.val m ∧ C.mem x (C.eval m)

/-- Only the direction from local comparisons to a global comparison
is needed at limits. In the other direction the coordinate rule is
used to compare the values of two members of the image family. -/
structure Rules : Prop where
  value : ∀ i t y, L.order.le t y → F.Contains i t y
  start : ∀ (i : Sites r tail) (t y : L.Cond), P.order.le (σ.down t) (σ.down y) →
    (∀ k : Sites r tail, r k.val i.val → F.Contains k t y) →
      (F.side i).order.le ((F.into i).down t) ((F.into i).down y)
  finish : ∀ t y, P.order.le (σ.down t) (σ.down y) →
    (∀ k, F.Contains k t y) → L.order.le t y

include F in
theorem label (p : P.Cond) (n : X) : D.Label i.val p n ↔ Reads r (j p).val i.val n := by
  constructor
  · rintro ⟨y,h,k⟩
    rwa [(F.image p y).mp h]
  exact fun k => ⟨_,(F.image p _).mpr rfl,k⟩

theorem compareAt (h : F.Compare q i) (m : L.order.le t q)
    (u : (F.side i).Cond) (l : (F.side i).order.le u ((F.into i).down t))
    (p : P.Cond) (a : P.order.le ((F.onto i).down u) p)
    (b : P.order.le ((F.onto i).down u) (σ.down (j p))) :
    (F.side i).order.le u ((F.into i).down (j p)) := by
  let v := (F.into i).splice t u
  have cut : (F.into i).down v = u := (F.into i).cut l
  have bottom : σ.down v = (F.onto i).down u := by rw [← F.chain i v,cut]
  have e : Requires σ j q v p :=
    ⟨L.order.trans ((F.into i).strengthen l) m,by rw [bottom]; exact a,by rw [bottom]; exact b⟩
  have z := h _ _ e
  rwa [cut] at z

end Ladder
#print axioms Ladder.compareAt
end LTF.CHOICE.Lift
