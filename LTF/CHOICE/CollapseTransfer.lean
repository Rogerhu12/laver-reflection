import LTF.CHOICE.Scope
import LTF.CHOICE.CollapseSolution

/-! From atomic transfer and the witness test to all logical
hypotheses of the local jump. -/
namespace LTF.CHOICE.Collapse.TVMap
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {i : X → Y} (E : TVMap r s i)
include E

theorem allAt {P : Y → Prop} (dp : TypedPure s i P) : (∀ x, P (i x)) ↔ ∀ y, P y := by
  refine ⟨?_,fun q x => q _⟩
  intro p y
  apply Classical.byContradiction
  intro n
  obtain ⟨x,h⟩ := E.tv _ (.neg dp) ⟨y,n⟩
  exact h (p x)

theorem exAt {P : Y → Prop} (dp : TypedPure s i P) : (∃ x, P (i x)) ↔ ∃ y, P y :=
  ⟨fun ⟨x,h⟩ => ⟨i x,h⟩,E.tv P dp⟩

theorem opAt (x y p : X) : OP r x y p ↔ OP s (i x) (i y) (i p) :=
  (E.op (m := i) (.param x) (.param y) (.param p)).agree x (validImage i x)

theorem readsAt (f x y : X) : Reads r f x y ↔ Reads s (i f) (i x) (i y) :=
  (E.reads (m := i) (.param f) (.param x) (.param y)).agree x (validImage i x)

theorem mapsAt (f a b : X) : MapsTo r f a b ↔ MapsTo s (i f) (i a) (i b) :=
  (E.maps (m := i) (.param f) (.param a) (.param b)).agree a (validImage i a)

theorem cofinalAt (f a b : X) : Cofinal r f a b ↔ Cofinal s (i f) (i a) (i b) :=
  (E.cofinal (m := i) (.param f) (.param a) (.param b)).agree a (validImage i a)

end LTF.CHOICE.Collapse.TVMap

namespace LTF.CHOICE.Collapse
open LTF.G
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
  {P Q T : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (f : Factors P Q T) (C : Q.Context (f.projection.project H)) (B : Base r) (E : P.Context H)
  {inc : Y → C.Universe} {move : Y → E.Universe} {a δ : Y}

theorem fromTV (e : TVMap s E.mem move)
    (fixed : ∀ x, s x δ → ∃ u, inc x = C.check B u ∧ move x = E.check B u)
    (large : ∃ u, inc δ = C.check B u ∧ E.mem (E.check B u) (move δ)) :
    Transfer f C B E s inc move a δ where
  fixed := fixed
  large := large
  edge x y := (e.edge x y).mp
  entry h x y := (e.readsAt h x y).mp
  map h x U := (e.mapsAt h x U).mp
  send b h _ := (e.cofinalAt h b δ).mp
  reflect U R := (e.branches a U R).mpr

#print axioms fromTV
end LTF.CHOICE.Collapse
