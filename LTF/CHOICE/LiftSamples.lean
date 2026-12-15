import LTF.CHOICE.Scope
import LTF.CHOICE.LiftDecisions

/-! Ground records for one internally indexed decreasing sequence.
The relation may contain many upper conditions per lower condition. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}

structure Samples (π : Projection P.order L.order) (μ : X) where
  stem : P.Cond
  cut : X
  store : Stored π cut
  data : X → X → X → Prop
  pure : Relation r data
  persistent : Persistent P data
  decide : ∀ s, P.order.le s stem → Decides P L cut μ data s.val

namespace Samples
variable (W : Samples π μ)

def mark (i s x : X) :=
  r i μ ∧ r x L.base ∧ Reads r P.graph s W.stem.val ∧
    (∃ a, Reads r W.cut x a ∧ Reads r P.graph s a) ∧ W.data i s x

theorem formula : Relation r W.mark := by
  intro Γ instScope i s x hi hs hx
  unfold mark
  apply TypedPure.both (.mem hi (.param μ))
  apply TypedPure.both (.mem hx (.param L.base))
  apply TypedPure.both (TypedPure.reads (.param P.graph) hs (.param W.stem.val))
  apply TypedPure.both
  · apply TypedPure.ex
    exact .both (TypedPure.reads (.param W.cut) (.wk hx) .top) (TypedPure.reads (.param P.graph) (.wk hs) .top)
  exact W.pure hi hs hx

def Select (s : P.Cond) (x : L.Cond) := ∃ i, W.mark i s.val x.val

variable {W} {s t : P.Cond} {x y : L.Cond} {i : X}

theorem down (m : W.mark i s.val x.val) : P.order.le s (π.down x) := by
  obtain ⟨a,h,e⟩ := m.2.2.2.1
  rw [← (W.store x a).mp h] at e
  exact e

theorem smaller (m : W.mark i s.val x.val) (l : P.order.le t s) : W.mark i t.val x.val :=
  ⟨m.1,m.2.1,P.order.trans l (show P.order.le s W.stem from m.2.2.1),
    ⟨_,(W.store x _).mpr rfl,P.order.trans l (down (s := s) (x := x) m)⟩,
    W.persistent _ _ l m.2.2.2.2⟩

theorem Select.below (a : W.Select s x) : P.order.le s (π.down x) := by
  obtain ⟨_,m⟩ := a
  exact down m

theorem Select.shrink (a : W.Select s x) (l : P.order.le t s) : W.Select t x := by
  obtain ⟨i,m⟩ := a
  exact ⟨i,smaller (s := s) (x := x) m l⟩

theorem unique {x y : X} (m : W.mark i s.val x) (n : W.mark i s.val y) : x = y :=
  (W.decide s m.2.2.1 i x m.1 m.2.1 m.2.2.2.2).1 y n.2.1 n.2.2.2.2

def Codes (W : Samples π μ) (g : X) :=
  ∀ (s : P.Cond) x, Reads r g s.val x ↔ ∃ i, W.mark i s.val x

theorem code (W : Samples π μ) (S : Base r) : ∃ g, W.Codes g := by
  have dp : Formula r (fun s x => ∃ i, W.mark i s x) := by
    intro Γ instScope s x hs hx
    apply TypedPure.ex
    exact W.formula .top (.wk hs) (.wk hx)
  obtain ⟨g,_,k⟩ := S.toSets.pack (P := fun s x => ∃ i, W.mark i s x) dp P.base L.base
  refine ⟨g,?_⟩
  intro s x
  rw [k]
  exact ⟨fun h => h.2.2,fun ⟨i,m⟩ => ⟨s.property,m.2.1,i,m⟩⟩

end Samples
#print axioms Samples.code
end LTF.CHOICE.Lift
