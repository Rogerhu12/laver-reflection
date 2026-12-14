import LTF.TOP3.MatrixFurther

/-! An arithmetic witness for a pair of simultaneous intervals.
The starting time, assignment and every age are encoded. -/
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

def Ticket (L : Series T h H l) (P : Slots T h M) (K j n x a : M) :=
  Live K j x ∧ (∃ y, Live K j y ∧ Walk j n x y) ∧
    ∃ i k u, a = addr i k u ∧ Inside L P n i k u

theorem Ticket.start (e : (Space L P K j).Step n w z) :
    ∃ x a, AtRow w x a ∧ Ticket L P K j n x a := by
  obtain ⟨time,_,i,row,col,dst⟩ := (show Point.Step n w.1 z.1 from e.1)
  refine ⟨_,_,⟨rfl,i,row,col,rfl⟩,w.2.property,⟨_,z.2.property,e.2⟩,_,_,_,
    rfl,by rw [← time]; exact z.1.bound,row,?_,?_⟩
  · rw [← time]
    change lt (image T i (L.col z.1.time) H) s
    rw [← dst]
    exact z.1.front.top
  change P.ok (image T i (L.col w.1.time) (num 0)) w.1.arg
  rw [← col]
  exact w.1.valid

theorem Ticket.realize (e : Ticket L P K j n x a) :
    ∃ w z : StateAt L P K j, AtRow w x a ∧ (Space L P K j).Step n w z := by
  obtain ⟨u,⟨y,v,f⟩,i,k,r,rfl,b⟩ := e
  obtain ⟨w,z,step,time,col,arg⟩ := b.realize
  refine ⟨(w,⟨x,u⟩),(z,⟨y,v⟩),⟨rfl,k,b.2.1,?_,?_⟩,step,f⟩
  · change w.col = image T k (L.col w.time)
    rw [time,col]
  change addr i k r = addr w.time k w.arg
  rw [time,arg]

theorem tickets (C : Chain T h H l X) (p : Env.Finite P b) (K j : M) :
    Definable₄ (fun n x a (_ : M) => Ticket C.series P K j n x a) := by
  have f : Definable₄ (Inside C.series P) := by
    have e : Inside C.series P = live s t h H l X P.ok := by
      funext n i j a
      exact propext (Inside.graph (P := P) C).symm
    rw [e]
    unfold Definable₄ live le
    repeat' first
      | apply E.Coded.PAQuery.dpAct
      | apply dpDigitAt
      | apply app₂ p.dom
      | apply dp_all
      | apply dp_imp
      | apply dp_ex
      | apply dp_and
      | apply dp_or
      | apply dp_lt
      | apply dp_eq
      | apply dt_var
      | apply dt_const
      | apply dt_add
  unfold Definable₄ Ticket addr
  repeat' first
    | apply app₂ (Stack.liveDef K)
    | apply app₄ Stack.walkDef
    | apply app₄ f
    | apply dp_ex
    | apply dp_and
    | apply dp_eq
    | apply dt_pair
    | apply dt_var
    | apply dt_const

theorem dpTicket (C : Chain T h H l X) (p : Env.Finite P b) (K j : M)
    {N : Nat} {f g u : (Fin N → M) → M} (a : DT f) (q : DT g) (r : DT u) :
    DP (fun e => Ticket C.series P K j (f e) (g e) (u e)) :=
  app₄ (R := fun n x a (_ : M) => Ticket C.series P K j n x a) (tickets C p K j) a q r r

#print axioms tickets
end LTF.TOP3.Command.Age.Matrix
