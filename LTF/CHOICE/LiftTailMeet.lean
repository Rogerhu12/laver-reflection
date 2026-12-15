import LTF.CHOICE.Scope
import LTF.CHOICE.LiftTailFilter
import LTF.CHOICE.CollapseMeet

/-! Density in the quotient is tested against each individual member
of the upper generic. A ground dense decision then gives a genuine hit. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {G : L.Cond → Prop} {C : P.Context (π.project G)}

namespace Residual
variable (R : Residual π C S)

private theorem observe (C : P.Context (π.project G)) (S : Base r) (A : C.Universe) :
    ∃ D, Collapse.Formula r D ∧ (∀ x, P.order.Open (fun p => D x p.val)) ∧
      ∀ x, C.mem (C.check S x) A ↔ ∃ q : P.Cond, π.project G q ∧ D x q.val := by
  have dp : TypedPure C.mem id (fun y => C.mem y A) := .mem .root (.param A)
  obtain ⟨U,d,mono,read⟩ := Poset.unary C dp
  let D := fun x p => ∃ a, P.checkName S x = a ∧ U a p
  refine ⟨D,?_,?_,?_⟩
  · intro Γ instScope x p hx hp
    unfold D
    apply TypedPure.ex
    exact .both (P.checkDef S (.wk hx) .top) (d .top (.wk hp))
  · rintro x p q l ⟨a,e,m⟩
    exact ⟨a,e,mono a l m⟩
  intro x
  apply (read (P.checkName S x)).trans
  constructor
  · rintro ⟨q,hq,m⟩
    exact ⟨q,hq,_,rfl,m⟩
  rintro ⟨q,hq,_,rfl,m⟩
  exact ⟨q,hq,m⟩

private theorem storedAbove (e : Stored π cut) (S : Base r)
    {D : X → X → Prop} (dp : Collapse.Formula r D) :
    ∃ b, ∀ p : L.Cond, r p.val b ↔ ∃ y : L.Cond, L.order.le p y ∧ D y.val (π.down p).val := by
  let U := fun p => ∃ x y, Reads r cut p x ∧ r y L.base ∧ Reads r L.graph p y ∧ D y x
  have d : TypedPure r id U := by
    unfold U
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (TypedPure.reads (.param cut) (.wk (.wk .root)) (.wk .top))
      (.both (.mem .top (.param L.base)) (.both (TypedPure.reads (.param L.graph) (.wk (.wk .root)) .top)
        (dp .top (.wk .top))))
  obtain ⟨b,k⟩ := S.sep _ d L.base
  refine ⟨b,?_⟩
  intro p
  apply (k p.val).trans
  constructor
  · rintro ⟨_,x,y,a,m,l,w⟩
    rw [← (e p x).mp a] at w
    exact ⟨⟨y,m⟩,l,w⟩
  rintro ⟨y,l,w⟩
  exact ⟨p.property,_,y.val,(e p _).mpr rfl,y.property,l,w⟩

theorem secondGround (e : Stored π cut) (h : L.Ground G) : R.tail.Ground R.second := by
  refine ⟨R.secondFilter h,?_⟩
  intro A u hu dense
  obtain ⟨w,k,rfl⟩ := R.names u
  obtain ⟨D,d,mono,read⟩ := observe C S A
  have each (p : L.Cond) (hp : G p) :
      ∃ q, L.order.le q p ∧ ∃ y : L.Cond, L.order.le q y ∧ D y.val (π.down q).val := by
    obtain ⟨x,hx,a,b⟩ := h.directed hp ((R.secondAt w k).mp hu)
    have hx' : π.project G (π.down x) := ⟨x,hx,P.order.refl _⟩
    obtain ⟨v,l,m⟩ := dense (R.name x hx') ((R.compare x w hx' k).mpr (π.quotOfLe hx' b))
    obtain ⟨y,j,rfl⟩ := R.names v
    obtain ⟨s,hs,c,_,f⟩ := (R.compare y x j hx').mp l
    obtain ⟨i,hi,g⟩ := (read y.val).mp m
    obtain ⟨t,_,ts,ti⟩ := C.gen.directed hs hi
    have low := P.order.trans ts c
    refine ⟨π.splice y t,L.order.trans (π.refineSplice c ts) (L.order.trans f a),
      y,π.strengthen low,?_⟩
    rw [π.cut low]
    exact mono _ ti g
  obtain ⟨q,hq,y,l,m⟩ := Collapse.groundHit S.toSets h (storedAbove e S d) each
  have j : π.project G (π.down y) := ⟨q,hq,π.mono l⟩
  exact ⟨R.name y j,⟨y,h.up l hq,rfl⟩,(read _).mpr ⟨π.down q,⟨q,hq,P.order.refl _⟩,m⟩⟩

end Residual
#print axioms Residual.secondGround
end LTF.CHOICE.Lift
