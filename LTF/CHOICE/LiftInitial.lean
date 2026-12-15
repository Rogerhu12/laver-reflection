import LTF.CHOICE.LiftExtension

/-! Prefix data at the smaller stages. Their carriers may have used
different sets of direct cuts. Beyond a prefix, its own length bounds
all of its support. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

structure Initial where
  onto : ∀ i, Projection P.order (F.side i).order
  route : ∀ i : Sites r tail, Route D i.val (onto i)
  chain : ∀ i x, (onto i).down (F.cut i x) = F.head x
  limits : ∀ b, r b direct → Ordinal r b
  graph : ∀ i (p : (F.side i).Cond), Trim r i.val p.val p.val
  extra : ∀ i (p : (F.side i).Cond), Ladder.Extra r ((onto i).down p).val tail p.val
  support : ∀ i (p : (F.side i).Cond) b, r b direct → ¬ r i.val b →
    Ladder.Bounded r tail p.val b
  labels : ∀ i (p : (F.side i).Cond) j n, r j tail → Reads r p.val j n → Reads r f j n
  compare : ∀ i x y,
    (F.side i).order.le (F.cut i x) (F.cut i y) ↔ P.order.le (F.head x) (F.head y) ∧
      ∀ k : Sites r tail, r k.val i.val → F.Local k x y

variable {F}

theorem Initial.earlier (h : F.Initial) : F.Earlier :=
  fun i x y l b => (h.compare i x y).mpr ⟨l,b⟩

theorem Initial.full (h : F.Initial) (i : Sites r tail) (p : (F.side i).Cond) :
    Candidate P tail direct f p.val := by
  refine ⟨⟨_,((h.onto i).down p).property,h.extra i p⟩,?_,h.labels i p⟩
  intro b m
  by_cases l : r i.val b
  · refine ⟨i.val,l,?_⟩
    intro j _ _ n t
    exact ((h.graph i p).read.mp t).1
  exact h.support i p b m l

def Initial.pad (h : F.Initial) (i : Sites r tail) (p : (F.side i).Cond) : Point r a :=
  ⟨p.val,(F.carrier _).mpr (h.full i p)⟩

theorem Initial.cutPad (h : F.Initial) (i : Sites r tail) (p : (F.side i).Cond) :
    F.cut i (h.pad i p) = p :=
  Subtype.ext ((F.trimmed i (h.pad i p)).unique F.sets (h.graph i p))

theorem Initial.mono (h : F.Initial) (i : Sites r tail) {x y : Point r a}
    (l : F.Le x y) : (F.side i).order.le (F.cut i x) (F.cut i y) :=
  h.earlier i x y l.1 (fun j _ => l.2 j)

end Family
end Stock
#print axioms Stock.Family.Initial.cutPad
end LTF.CHOICE.Lift
