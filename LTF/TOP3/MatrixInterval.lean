import LTF.TOP3.MatrixReuse

/-! Quantification over intervals can be represented by the address at
which each interval starts. The row visible in the sign may differ
from the row certifying the step, so the comparison uses the row
independence theorem at the same trial point. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}

variable {p : Env.Finite P b}

def Interval (L : Series T h H l) (P : Slots T h M) (K j B v n c : M) :=
  ∀ i r w x y z k, Inside L P n i r w → Live K j x → Live K j y →
    Stack.Walk j n x y → Rank.no c = k → Link k j x z → ¬ minus B v c z (addr i r w)

theorem intervalAt
    (q : Keeps L (Env.slots p d) K R (Rank.no c) (minus B v c))
    (h : le (add R (Rank.no c)) H) :
    Cost L p K j d B v n c ↔ Interval L (Env.slots p d) K j B v n c := by
  constructor
  · intro yes i r a x y z k live start stop walk eq link no
    obtain ⟨w,u,path,time,col,arg⟩ := live.realize
    rw [← eq] at link
    refine yes (w,⟨x,start⟩) (u,⟨y,stop⟩) ⟨path,walk⟩ ⟨z,link,r,live.2.1,?_,?_⟩
    · change w.col = image T r (L.col w.time)
      rw [time,col]
    change minus B v c z (addr w.time r w.arg)
    rw [time,arg]
    exact no
  intro yes w z step bad
  have base : Point.Step n w.1 z.1 := step.1
  obtain ⟨time,_,r,row,src,dst⟩ := base
  obtain ⟨x,link,shown⟩ := bad
  have start : Inside L (Env.slots p d) n w.1.time r w.1.arg := by
    refine ⟨by rw [← time]; exact z.1.bound,row,?_,?_⟩
    · rw [← time]
      change lt (image T r (L.col z.1.time) H) s
      rw [← dst]
      exact z.1.front.top
    change (Env.slots p d).ok (image T r (L.col w.1.time) (num 0)) w.1.arg
    rw [← src]
    exact w.1.valid
  exact yes _ _ _ _ _ _ _ start w.2.property z.2.property step.2 rfl link
    ((q.seen h (link.live w.2.property) w.1 row src).mp shown)

private theorem insideDef (C : Chain T h H l X) (p : Env.Finite P b) :
    Definable₄ (Inside C.series P) := by
  have eq : Inside C.series P = live s t h H l X P.ok := by
    funext n i r x
    exact propext (Inside.graph (P := P) C).symm
  rw [eq]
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

theorem intervalDef (C : Chain T h H l X) (p : Env.Finite P b) (K j B v : M) :
    Definable₂ (Interval C.series P K j B v) := by
  unfold Definable₂ Interval addr
  repeat' first
    | apply app₄ (insideDef C p)
    | apply app₂ (Stack.liveDef K)
    | apply app₄ Stack.walkDef
    | apply app₄ Stack.linkDef
    | apply app₂ (R := fun c i : M => Rank.no c = i) Rank.noDef
    | apply dpMinus
    | apply dp_all
    | apply dp_not
    | apply dp_imp
    | apply dt_pair
    | apply dt_const
    | apply dt_var

#print axioms intervalAt
#print axioms intervalDef
end LTF.TOP3.Command.Age.Matrix
