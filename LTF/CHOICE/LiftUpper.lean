import LTF.CHOICE.LiftMerge

/-! Every intermediate restriction is a projection too. The glb law
uses the old comparison below the cut and the unchanged tail above
the cut. -/
namespace LTF.CHOICE.Lift
open LTF.G LTF.CHOICE.Collapse
variable {X Γ : Type} {r : X → X → Prop} {i p a t b c v f u : X}


variable {P Q : Poset r} {D : Network P} {A : Parameters X}
  {tail levels direct d k l n : X}

namespace Stock

variable {x y z : X}

namespace Family
variable (F : Family D tail direct f a)

variable {F}

namespace Initial
variable (h : F.Initial) (i : Sites r tail) {x t : Point r a} {p : (F.side i).Cond}

noncomputable def swap (x : Point r a) (p : (F.side i).Cond) : Point r a :=
  Classical.choose (h.merge i p x)

theorem swapped (x : Point r a) (p : (F.side i).Cond) :
    F.cut i (h.swap i x p) = p ∧
      ∀ k, r k tail → ¬ r k i.val → ∀ n, Reads r (h.swap i x p).val k n ↔ Reads r x.val k n :=
  Classical.choose_spec (h.merge i p x)

theorem strengthen (l : (F.side i).order.le p (F.cut i x)) : F.Le (h.swap i x p) x := by
  have e := h.swapped i x p
  have b := (h.compare i (h.swap i x p) x).mp (by rwa [e.1])
  refine ⟨b.1,?_⟩
  intro k H C hp n y z u
  by_cases m : r k.val i.val
  · exact b.2 k m C hp n y z u
  exact ⟨n,(e.2 _ k.property m n).mpr y,u⟩

theorem greatest (l : F.Le t x) (c : (F.side i).order.le (F.cut i t) p) :
    F.Le t (h.swap i x p) := by
  have e := h.swapped i x p
  have b := (h.compare i t (h.swap i x p)).mp (by rwa [e.1])
  refine ⟨b.1,?_⟩
  intro k H C hp n y z u
  by_cases m : r k.val i.val
  · exact b.2 k m C hp n y z u
  exact l.2 k C hp n ((e.2 _ k.property m n).mp y) z u

variable (g : X) (k : ∀ x y : Point r a, Reads r g x.val y.val ↔ F.Le x y)

noncomputable def upper :
    Projection (F.side i).order (F.ordered g k h.earlier).order where
  down := F.cut i
  splice := h.swap i
  mono := fun {x y} l => h.mono i ((k x y).mp l)
  cut := fun {x p} _ => (h.swapped i x p).1
  strengthen := fun {x p} l => (k _ _).mpr (h.strengthen i l)
  glb := fun {x y p} _ m l => (k _ _).mpr (h.greatest i ((k y x).mp m) l)

end Initial
end Family
end Stock
#print axioms Stock.Family.Initial.upper
end LTF.CHOICE.Lift
