import LTF.CHOICE.CollapseSuborder

/-! The extension of the lower rank segment is precisely the new
rank segment. In particular its image is closed under all ambient
slices, not merely sets definable from the smaller parameters. -/
namespace LTF.CHOICE.Collapse
open LTF.G Valuation
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  {Q : LTF.CHOICE.Poset r} {P : LTF.CHOICE.Poset s} {H : P.Cond → Prop}
  {d V : Y}

theorem carriesOfLow (I : Initial r s i) (P : LTF.CHOICE.Poset s)
    (base : ∃ b, i b = P.base) (graph : ∃ g, i g = P.graph) :
    ∃ Q, Carries r s i Q P := by
  obtain ⟨b,e⟩ := base
  obtain ⟨g,m⟩ := graph
  have mb (x) (mx : r x b) : s (i x) P.base := e ▸ (I.edge _ _).mp mx
  have le (x y) : Reads r g x y ↔ Reads s P.graph (i x) (i y) := by
    rw [← m]
    exact oldRead I
  let Q : LTF.CHOICE.Poset r := {
    base := b
    graph := g
    refl := fun x mx => (le x x).mpr (P.refl _ (mb x mx))
    trans := fun {x y z} mx my mz l k => (le x z).mpr
      (P.trans (mb x mx) (mb y my) (mb z mz) ((le _ _).mp l) ((le _ _).mp k)) }
  exact ⟨Q,I,e,m⟩

namespace Carries
variable (h : Carries r s i Q P) (A : Base r) (B : Base s)
  (C : P.Context H) (D : Q.Context (h.pre H))

theorem inclusion :
    ∃ j : D.Universe → C.Universe, Initial D.mem C.mem j ∧
      (∀ x, j (D.eval x) = C.eval (i x)) ∧
      (∀ x, j (D.check A x) = C.check B (i x)) := by
  obtain ⟨F,g⟩ := C.checkedFilter B
  have old : FilterSet P H C.mem (C.check B) F := g
  have u := h.filter old
  have I := composite h.initial (C.initial B)
  refine ⟨extend D I (C.base B) u,liftInitial D I (C.base B) u,?_,?_⟩
  · exact fun x => selfValue C B old (i x)
  exact fun x => liftCheck D A I (C.base B) u x

theorem extension (lim : Limit s d) (source : RankStage s d V)
    (range : ∀ y, s y V ↔ ∃ x, i x = y)
    (reg : ∀ x, s x V → RegularOn s x d)
    {W : C.Universe} (target : RankStage C.mem (C.check B d) W) :
    ∃ j : D.Universe → C.Universe, Initial D.mem C.mem j ∧
      (∀ x, j (D.eval x) = C.eval (i x)) ∧
      (∀ x, j (D.check A x) = C.check B (i x)) ∧
      (∀ y, C.mem y W ↔ ∃ z, j z = y) ∧
      (∀ t, Slice D.mem (fun z => C.mem (j z) t)) := by
  obtain ⟨j,I,e,c⟩ := h.inclusion A B C D
  have small := (range P.base).mpr ⟨Q.base,h.base⟩
  obtain ⟨low,_,_⟩ := C.preserveStrong B lim source small reg target
  have ontoLow (y) : C.mem y W ↔ ∃ z, j z = y := by
    apply (low y).trans
    constructor
    · rintro ⟨a,m,rfl⟩
      obtain ⟨u,rfl⟩ := (range _).mp m
      exact ⟨_,e u⟩
    rintro ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := D.rep z
    exact ⟨i u,(range _).mpr ⟨u,rfl⟩,(e u).symm⟩
  have seg : SegmentAt D.mem C.mem j (C.check B d) := ⟨I,W,target,ontoLow⟩
  exact ⟨j,I,e,c,ontoLow,seg.cut (C.base B).toSets⟩

end Carries
#print axioms Carries.extension
end LTF.CHOICE.Collapse
