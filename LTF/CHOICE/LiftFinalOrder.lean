import LTF.CHOICE.LiftCoordinate

/-! For a one-coordinate tail the existential ground comparison
is equivalent to inclusion of the evaluated graphs. -/
namespace LTF.CHOICE.Lift
open LTF.G
variable {X : Type} {r : X → X → Prop} {P L : Poset r}
  {π : Projection P.order L.order} {S : Base r} {cut : X}
  {H : P.Cond → Prop} {G : L.Cond → Prop} {C : P.Context H}
open Collapse
variable {d k l pool n m i e : X}
namespace Final
variable (D : Final π d k l pool i) {x y : L.Cond}
include D

theorem defaultSplice {p : P.Cond} (h : P.order.le p (π.down x))
    (a : Stock.Default r e x.val i n) : Stock.Default r e (π.splice x p).val i n := by
  rcases a with b|⟨b,f⟩
  · exact .inl ((D.splice x p h n).mpr b)
  exact .inr ⟨b,fun k z => f k ((D.splice x p h k).mp z)⟩

theorem compare (C : P.Context H) (empty : ∀ z, ¬ r z e)
    (a : Stock.Default r e x.val i n) (b : Stock.Default r e y.val i m)
    (hx : H (π.down x)) (hy : H (π.down y)) :
    π.Quot H x y ↔ ∀ z, C.mem z (C.eval m) → C.mem z (C.eval n) := by
  constructor
  · rintro ⟨p,hp,l,_,k⟩ z t
    have u := ((D.order _ _).mp k).2 C (by rw [π.cut l]; exact hp)
    obtain ⟨v,j,r'⟩ := (b.member C empty (D.one y) z).mp t
    obtain ⟨w,g,f⟩ := u v j z r'
    exact (a.member C empty (D.one x) z).mpr ⟨w,(D.splice x p l w).mp g,f⟩
  intro sub
  obtain ⟨R,_,_,h⟩ := Stock.subsetFormula r
  obtain ⟨p,hp,w⟩ := (h C (m,n)).mp sub
  obtain ⟨q,hq,l,k,t⟩ := C.gen.toFilter.three hx hy hp
  refine ⟨q,hq,l,k,(D.order _ _).mpr ⟨?_,?_⟩⟩
  · rw [π.cut l]
    exact k
  intro G E g v a' z e'
  rw [π.cut l] at g
  have ev := (h E (m,n)).mpr ⟨p,E.gen.up t g,w⟩
  have old := ev z ((b.member E empty (D.one y) z).mpr ⟨v,a',e'⟩)
  obtain ⟨u,o,s⟩ := (a.member E empty (D.one x) z).mp old
  exact ⟨u,(D.splice x q l u).mpr o,s⟩

end Final
#print axioms Final.compare
end LTF.CHOICE.Lift
