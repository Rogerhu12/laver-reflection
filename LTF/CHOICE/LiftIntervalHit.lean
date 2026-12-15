import LTF.CHOICE.LiftIntervalTest

/-! A common stronger condition below the two projections suffices
to witness a splice in the intermediate filter. -/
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
variable {J : (F.side i).Cond → Prop}

theorem selected (C : (F.side i).Context J)
    (comp : F.Compare W q i) (l : L.order.le t q) (hit : J ((F.into i).down t))
    {p : P.Cond} (m : W.Select p x) (hp : (F.onto i).project J p) :
    J ((F.into i).down x) := by
  obtain ⟨w,hw,k⟩ := hp
  obtain ⟨z,hz,a,b⟩ := C.gen.directed hit hw
  let v := (F.into i).splice t z
  have cut : (F.into i).down v = z := (F.into i).cut a
  have base : π.down v = (F.onto i).down z := by rw [← F.chain i v,cut]
  have d : P.order.le (π.down v) p := by
    rw [base]
    exact P.order.trans ((F.onto i).mono b) k
  have e := comp v x (L.order.trans ((F.into i).strengthen a) l) (m.shrink d)
  rw [cut] at e
  exact C.gen.up e hz

theorem spliced (C : (F.side i).Context J)
    (hit : J ((F.into i).down x)) {p : P.Cond}
    (hp : (F.onto i).project J p) (l : P.order.le p (π.down x)) :
    J ((F.into i).down (π.splice x p)) := by
  obtain ⟨w,hw,k⟩ := hp
  obtain ⟨z,hz,a,b⟩ := C.gen.directed hit hw
  let v := (F.into i).splice x z
  have cut : (F.into i).down v = z := (F.into i).cut a
  have d : P.order.le (π.down v) p := by
    rw [← F.chain i v,cut]
    exact P.order.trans ((F.onto i).mono b) k
  have e := (F.into i).mono (π.glb l ((F.into i).strengthen a) d)
  change (F.side i).order.le ((F.into i).down v) _ at e
  rw [cut] at e
  exact C.gen.up e hz

theorem covers (rules : F.Rules) (C : (F.side i).Context J)
    (hit : J ((F.into i).down x)) (order : π.Quot ((F.onto i).project J) x y)
    {n : X} (m : Reads r y.val i.val n) {z w : C.Universe} (k : Reads C.mem (C.eval n) z w) :
    ∃ v, Reads r x.val i.val v ∧ Reads C.mem (C.eval v) z w := by
  obtain ⟨p,hp,l,_,d⟩ := order
  obtain ⟨a,b,c⟩ := k
  obtain ⟨v,e,h⟩ := rules.value i _ _ d C (F.spliced C hit hp l) n m a b
  exact ⟨v,rules.swap i x p l v e,a,h,c⟩

end Interval
#print axioms Interval.covers
end LTF.CHOICE.Lift
