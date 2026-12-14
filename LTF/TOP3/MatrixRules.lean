import LTF.TOP3.MatrixDense
import LTF.TOP3.MatrixRateCost

/-! The two rules of inference. An implication can use a choice
at its left operand. A universal formula refuted at an assignment
gives an instance refuted at a changed assignment with all clocks
and the whole starting interval preserved. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {w z o : StateAt L P K j} {X : M}

variable {p : Env.Finite P b}

theorem Update.lift (u : Update e i w o) (s : (Space L P K j).Step n w z) :
    ∃ t, (Space L P K j).Step n o t ∧ Update e i z t := by
  obtain ⟨y,h,l⟩ := (e.changes L i).lift (w := w.1) (v := z.1) (u := o.1) (n := n)
    s.1 trivial u.1
  have a : (Stack.frame K j).Step n o.2 z.2 := by rw [← u.2]; exact s.2
  exact ⟨(y,z.2),⟨h,a⟩,l,rfl⟩

theorem generalizeAt (g : Lines L (Env.edit p d) atom K R B v d) (q : le (add R j) H)
    (l : lt (quant i a) d) (u : Small j (quant i a)) (r : RateCost L p K j d B v n a) :
    RateCost L p K j d B v n (quant i a) := by
  refine ⟨l,?_⟩
  intro w z s bad
  obtain ⟨o,t,h⟩ := (g.instanceAt w l (u.wide q)).mp bad
  obtain ⟨t',f,_⟩ := t.lift s
  exact r.2 o t' f h

theorem modusAt (g : Lines L (Env.edit p d) atom K R B v d) (q : le (add R j) H)
    (l : lt (arrow a c) d) (u : Small j (arrow a c))
    (f : Choice L (Env.slots p d) K j R B v a)
    (r : RateCost L p K j d B v n (arrow a c)) (t : RateCost L p K j d B v n a) :
    RateCost L p K j d B v (add (depth a) n) c := by
  have low := lt_trans (Height.right ..) l
  refine ⟨low,?_⟩
  intro w z s bad
  obtain ⟨o,y,m,h,yes|no⟩ := f n w z s
  · have b := m.carry q (g c low).2.1 u.imp.2.2 bad
    exact r.2 o y h ((g.joined o l (u.wide q) u).2.mpr ⟨yes,b⟩)
  exact t.2 o y h no

#print axioms generalizeAt
#print axioms modusAt
end LTF.TOP3.Command.Age.Matrix
