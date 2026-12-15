import LTF.TOP3.MatrixClash

/-! A common extension relation on actual addresses and ages.
The last coordinate can grow. This is enough for every test
read by a subsign, including the two cases of an implication. -/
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

def Further (R : M) (w z : StateAt L P K j) :=
  Stack.Push j w.2.val z.2.val ∧ ∀ F : Prefix P (add R j),
    F.holds w.1.arg w.1.col → F.holds z.1.arg z.1.col

theorem Further.trans (p : Further R w z) (q : Further R z o) : Further R w o :=
  ⟨(Stack.laws K j).2.2.1 _ _ _ w.2.property z.2.property o.2.property p.1 q.1,
    fun F h => q.2 F (p.2 F h)⟩

theorem Further.step (q : le (add R j) H) (e : (Space L P K j).Step n w z) :
    Further R w z :=
  ⟨(Stack.ordered K j).walk (n := n) (x := w.2) (y := z.2) e.2,
    fun F => (F.test L q).stable (w := w.1) (v := z.1) e.1⟩

theorem Further.move (q : le (add R j) H) (e : (Space L P K j).Move w z) :
    Further R w z :=
  ⟨e.2,fun F => (F.test L q).cov (w := w.1) (v := z.1) e.1⟩

theorem Further.carry (p : Further R w z) (q : le (add R j) H) (f : Keeps L P K R i U)
    (l : le i j) : Shown i U w → Shown i U z := by
  rintro ⟨x,m,d⟩
  obtain ⟨y,b⟩ := Stack.link l z.2.property
  have k := m.live w.2.property
  have a := add_le_add_left l R
  have low := le_trans a q
  exact ⟨y,b,f.push low k (b.live z.2.property) (m.push b w.2.property z.2.property p.1)
    z.1 (f.travel low k w.1 z.1 (fun F => p.2 (F.weaken a)) d)⟩

def AtRow (w : StateAt L P K j) (x a : M) :=
  w.2.val = x ∧ ∃ i, Row T h i ∧ w.1.col = image T i (L.col w.1.time) ∧
    a = addr w.1.time i w.1.arg

theorem onAddress (q : le (add R j) H) (m : AtRow w x a) (n : AtRow z y b) :
    Further R w z ↔ Stack.Push j x y ∧ Reach L P (add R j) a b := by
  obtain ⟨rfl,k,e,h,rfl⟩ := m
  obtain ⟨rfl,u,f,t,rfl⟩ := n
  have l := w.1.active q e h
  have r := z.1.active q f t
  constructor
  · rintro ⟨p,a⟩
    let U := fun z => z = addr w.1.time k w.1.arg
    have start : (hull L P q U).holds w.1.arg w.1.col := by
      rw [h]
      exact ⟨_,_,_,l,rfl,Span.refl (l.front q) l.2.2.2⟩
    obtain ⟨i,k',x',v,b,s⟩ := a _ start
    obtain ⟨rfl,rfl,rfl⟩ := addr_inj b
    rw [t] at s
    exact ⟨p,_,_,_,_,_,_,rfl,rfl,v,r,s⟩
  rintro ⟨p,i₁,k₁,x₁,i₂,k₂,x₂,a,b,o,o',m⟩
  obtain ⟨rfl,rfl,rfl⟩ := addr_inj a
  obtain ⟨rfl,rfl,rfl⟩ := addr_inj b
  rw [← h,← t] at m
  exact ⟨p,fun F => m.pass (w.1.front.cut q) (z.1.front.cut q) w.1.valid F⟩

#print axioms onAddress
#print axioms Further.carry
end LTF.TOP3.Command.Age.Matrix
