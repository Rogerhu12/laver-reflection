import LTF.TOP3.MatrixTicket

/-! Deciding a formula on a continuation, for every internal
length of the remaining interval. Quantification over states
is equivalent to quantification over their numerical tickets. -/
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

def Choice (L : Series T h H l) (P : Slots T h M) (K j R B v c : M) :=
  ∀ n (w z : StateAt L P K j), (Space L P K j).Step (add (depth c) n) w z →
    ∃ o t, Further R w o ∧ (Space L P K j).Step n o t ∧
      (Positive B v c o ∨ Negative B v c o)

def ChooseAt (L : Series T h H l) (P : Slots T h M) (K j R B v c : M) :=
  ∀ n x a, Ticket L P K j (add (depth c) n) x a →
    ∃ y u, Ticket L P K j n y u ∧ Stack.Push j x y ∧ Reach L P (add R j) a u ∧
      (Earlier (Rank.yes c) j (plus B v c) y u ∨ Earlier (Rank.no c) j (minus B v c) y u)

variable (g : Lines L e atom K R B v d)
include g

theorem Lines.choiceAt (q : le (add R j) H) (l : lt c d) (f : Small j c) (r : AtRow w x a) :
    (Positive B v c w ∨ Negative B v c w) ↔
      (Earlier (Rank.yes c) j (plus B v c) x a ∨ Earlier (Rank.no c) j (minus B v c) x a) := by
  obtain ⟨rfl,k,e,u,rfl⟩ := r
  have t := g.sameRow w l f q e u
  exact or_congr t.1 t.2

theorem Lines.choiceIff (q : le (add R j) H) (l : lt c d) (f : Small j c) :
    Choice L P K j R B v c ↔ ChooseAt L P K j R B v c := by
  constructor
  · intro t n x a p
    obtain ⟨w,z,u,e⟩ := p.realize
    obtain ⟨o,y,k,b,h⟩ := t n w z e
    obtain ⟨r,j,v,t⟩ := Ticket.start b
    have m := (onAddress q u v).mp k
    exact ⟨r,j,t,m.1,m.2,(g.choiceAt q l f v).mp h⟩
  intro t n w z e
  obtain ⟨x,a,u,p⟩ := Ticket.start e
  obtain ⟨y,r,d,m,k,h⟩ := t n x a p
  obtain ⟨o,a,v,b⟩ := d.realize
  exact ⟨o,a,(onAddress q u v).mpr ⟨m,k⟩,b,(g.choiceAt q l f v).mpr h⟩

#print axioms Lines.choiceIff
end LTF.TOP3.Command.Age.Matrix
