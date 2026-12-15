import LTF.CHOICE.LiftDirect
import LTF.CHOICE.LiftPadded

/-! Criteria at the critical cuts. The only size test on old prefixes
is in the old extension. The crucial union coordinate bound in each
later extension is a consequence of that test and direct support. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P L : Poset r} {D : Network P} {tail : X}
  {σ : Projection P.order L.order} {j : P.Cond → L.Cond}

namespace Ladder
variable (F : Ladder D tail σ j) {q t : L.Cond} {i : Sites r tail}

variable {S : Base r} {A : Parameters X} {β : X}

structure Entry (S : Base r) (A : Parameters X) (β : X) (i : Sites r tail) where
  d : X
  k : X
  w : X
  level : X
  params : Params A r i.val d k w
  regular : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    Regular C.mem (C.eval d)
  legal : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H) (y : L.Cond),
    H ((F.into i).down y) → ∀ n, Reads r y.val i.val n →
      Condition C.mem (C.eval d) (C.eval k) (C.eval w) (C.eval n)
  large : ∀ {H : (F.side i).Cond → Prop} (C : (F.side i).Context H),
    ∀ x, r x β → C.mem (C.check S x) (C.eval d)

variable {F}

def Direct.coordinate (d : F.Direct S β) (g : F.Entry S A β i) :
    F.Coordinate S A i where
  d := g.d
  k := g.k
  w := g.w
  level := g.level
  params := g.params
  regular := g.regular
  legal := g.legal
  short := d.short g.large

end Ladder

open LTF.DESCENT LTF.A.Model

namespace Series
variable {M : Type} [Ops M] [IsPA M] {w : World M X} {U : Series w}
  {n : M} {S₀ : Base w.mem} {D₀ : Network (U.pos (S n))}
  {b₀ t₀ : X} {A₀ : Parameters X} {limits : X → Prop}
  {F₀ : Ladder D₀ t₀ (U.link (S n)) (U.image (S n))}

def critical (sq : Square (U.link n) (U.link (S n)) (U.image n) (U.image (S n)))
    (laws : F₀.Rules) (d : F₀.Direct S₀ b₀) (g : ∀ i, F₀.Entry S₀ A₀ b₀ i)
    (admission : F₀.Admission (fun i => d.coordinate (g i)) limits) : U.Step S₀ n :=
  ⟨D₀,t₀,F₀,sq,laws,A₀,limits,fun i => d.coordinate (g i),admission⟩

end Series
#print axioms Series.critical
end LTF.CHOICE.Lift
