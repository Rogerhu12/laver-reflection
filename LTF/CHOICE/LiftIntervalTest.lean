import LTF.CHOICE.LiftInterval

/-! The failed comparisons form a subset of the ground interval.
Only the selected pairs and the stored graphs enter its definition. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {μ : X}
variable {N : Network P} {W : Samples π μ} {u : X} {q t x y : L.Cond}
namespace Interval
variable (F : Interval N u π) {i : Sites r u} {A : Parameters X}

def Test (Fbottom q i : X) :=
  ∀ t x, r t L.base → r x L.base → Reads r L.graph t q →
    (∃ a, Reads r Fbottom t a ∧ Reads r N.image a x) →
    ∃ y z, (∃ g, Reads r F.cuts i g ∧ Reads r g t y) ∧
      (∃ g, Reads r F.cuts i g ∧ Reads r g x z) ∧ N.Stronger i y z

theorem testPure (g q : X) : Pure r id (F.Test g q) := by
  unfold Test
  apply Pure.all
  apply Pure.all
  apply Pure.imp (.mem (.wk .top) (.param L.base))
  apply Pure.imp (.mem .top (.param L.base))
  apply Pure.imp (Pure.reads (.param L.graph) (.wk .top) (.param q))
  apply Pure.imp
  · apply Pure.ex
    exact .both (Pure.reads (.param g) (.wk (.wk .top)) .top)
      (Pure.reads (.param N.image) .top (.wk .top))
  apply Pure.ex
  apply Pure.ex
  exact .both (Network.pathFormula (r := r) F.cuts (.wk (.wk (.wk (.wk .root)))) (.wk (.wk (.wk .top))) (.wk .top))
    (.both (Network.pathFormula (r := r) F.cuts (.wk (.wk (.wk (.wk .root)))) (.wk (.wk .top)) .top)
      (Network.pathFormula (r := r) N.orders (.wk (.wk (.wk (.wk .root)))) (.wk .top) .top))

theorem internal (S : Base r) (g : W.Codes N.image) (q : L.Cond) :
    (modelIndex u S.toSets.foundation).internal (F.Compare W q) := by
  apply internalOfPure u S.toSets.foundation S.sep (F.testPure W.cut q.val)
  intro i
  constructor
  · rintro h t x mt mx l ⟨a,k,e⟩
    let z : L.Cond := ⟨t,mt⟩
    let v : L.Cond := ⟨x,mx⟩
    rw [← (W.store z a).mp k] at e
    exact ⟨_,_,(F.trim i z _).mpr rfl,(F.trim i v _).mpr rfl,_,
      ((F.route i).order _).mpr rfl,h z v l ((g _ _).mp e)⟩
  intro h t x l m
  obtain ⟨y,z,a,b,c,d,e⟩ := h _ _ t.property x.property l
    ⟨_,(W.store t _).mpr rfl,(g _ _).mpr m⟩
  rw [← (F.trim i t y).mp a,← (F.trim i x z).mp b,((F.route i).order c).mp d] at e
  exact e

end Interval
#print axioms Interval.internal
end LTF.CHOICE.Lift
