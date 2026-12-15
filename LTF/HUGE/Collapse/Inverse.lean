import LTF.HUGE.Collapse.Levels

/-! The inverse collapse is a bijection onto the hull and preserves
membership. Its restriction to the ordinals is the trace enumeration. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {M V W g : X}

structure Inverse (r : X → X → Prop) (e V M W : X) : Prop where
  Z : Kit r
  sub : Sub r M W
  onto : Onto r e V M
  inj : Injects r e
  edge : ∀ i j u v, Reads r e i u → Reads r e j v → (r i j ↔ r u v)

namespace Inverse
variable (E : Inverse r e V M W)
include E

theorem maps : MapsTo r e V W :=
  ⟨E.onto.1.1,E.onto.1.2.1,fun _ _ h => E.sub _ (value E.onto.1 h)⟩

theorem equal (p : Reads r e i u) (q : Reads r e j v) : i = j ↔ u = v := by
  constructor
  · rintro rfl
    exact unique E.onto.1 p q
  rintro rfl
  exact E.inj _ _ _ p q

end Inverse

theorem Geometry.inverse (H : Geometry r t x M) (E : Curve r x t a g) :
    ∃ e, Inverse r e (H.Z.B.stage a) M (H.Z.B.stage t) ∧
      ∀ i, r i a → ∀ y, Reads r g i y → Reads r e i y := by
  obtain ⟨f,C⟩ := H.collapse
  obtain ⟨into,onto⟩ := H.levels C E
  have p : D2 r (fun y z => Reads r f z y) := fun u v => .reads (par f) v u
  obtain ⟨e,m,n⟩ := H.Z.select (H.Z.B.stage a) M (R := fun y z => Reads r f z y) p (by
    intro y h
    obtain ⟨z,g,_,w⟩ := onto y h
    exact ⟨z,g,w⟩)
  have rev : ∀ z, r z M → ∀ y, Reads r f z y → Reads r e y z := by
    intro z zm y h
    obtain ⟨u,w,um⟩ := read m (into z zm (H.carrier z zm) y h)
    have eq := C.injective u um z y zm (n y u w) h
    exact eq ▸ w
  refine ⟨e,⟨H.Z,H.carrier,⟨m,?_⟩,?_,?_⟩,?_⟩
  · intro z zm
    obtain ⟨y,h,_⟩ := C.total z zm
    exact ⟨y,into z zm (H.carrier z zm) y h,rev z zm y h⟩
  · intro i j z u v
    exact C.same (value m u) (n i z u) (n j z v)
  · intro i j u v d s
    exact (C.edge (value m d) (value m s) (n i u d) (n j v s)).symm
  intro i l y gy
  exact rev y (H.member (E.out i l y gy).1) i (H.ordinals C E i l y gy)

#print axioms Geometry.inverse
end LTF.HUGE.Standard.Collapse
