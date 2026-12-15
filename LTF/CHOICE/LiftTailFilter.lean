import LTF.CHOICE.LiftResidual

/-! The upper generic induces a filter in the residual order. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {G : L.Cond → Prop} {C : P.Context (π.project G)}

namespace Residual
variable (R : Residual π C S)

def second (z : R.tail.Cond) := ∃ x : L.Cond, G x ∧ C.check S x.val = z.val

theorem secondAt (x : L.Cond) (h : π.project G (π.down x)) :
    R.second (R.name x h) ↔ G x := by
  refine ⟨?_,fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  have a : y = x := Subtype.ext (C.checkInject S _ x.val e)
  exact a ▸ hy

theorem secondFilter (h : L.Ground G) : Filter R.tail.order R.second := by
  have proj (x : L.Cond) (hx : G x) : π.project G (π.down x) := ⟨x,hx,P.order.refl _⟩
  obtain ⟨w,hw⟩ := h.inhabited
  refine ⟨⟨R.name w (proj w hw),w,hw,rfl⟩,?_,?_⟩
  · intro u v a m
    obtain ⟨x,i,rfl⟩ := R.names u
    obtain ⟨y,j,rfl⟩ := R.names v
    obtain ⟨s,⟨z,hz,l⟩,k,_,b⟩ := (R.compare x y i j).mp a
    obtain ⟨t,ht,tx,tz⟩ := h.directed ((R.secondAt x i).mp m) hz
    exact (R.secondAt y j).mpr
      (h.up (L.order.trans (π.glb k tx (P.order.trans (π.mono tz) l)) b) ht)
  intro u v m n
  obtain ⟨x,i,rfl⟩ := R.names u
  obtain ⟨y,j,rfl⟩ := R.names v
  obtain ⟨z,hz,a,b⟩ := h.directed ((R.secondAt x i).mp m) ((R.secondAt y j).mp n)
  exact ⟨R.name z (proj z hz),⟨z,hz,rfl⟩,
    (R.compare _ _ _ _).mpr (π.quotOfLe (proj z hz) a),
    (R.compare _ _ _ _).mpr (π.quotOfLe (proj z hz) b)⟩

end Residual
#print axioms Residual.secondFilter
end LTF.CHOICE.Lift
