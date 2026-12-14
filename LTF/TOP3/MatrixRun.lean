import LTF.TOP3.MatrixReplay
import LTF.TOP3.AgeJoint
import LTF.TOP3.OrbitSign

/-! A line of the table can be used as a test on any later
stack level. Reading it through any row for the same actual
point gives the same answer. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


variable {w₀ z₀ : Point L P}
abbrev StateAt (L : Series T h H l) (P : Slots T h M) (K j : M) :=
  Joint L P (Stack.frame K j)

abbrev Space (L : Series T h H l) (P : Slots T h M) (K j : M) :=
  frame L P (Stack.frame K j)

def InRow (U : M → M → Prop) (w : Point L P) (x : M) :=
  ∃ a, Row T h a ∧ w.col = image T a (L.col w.time) ∧ U x (addr w.time a w.arg)

def Shown (i : M) (U : M → M → Prop) (w : StateAt L P K j) :=
  ∃ x, Link i j w.2.val x ∧ InRow U w.1 x

theorem shownAt {w : StateAt L P K j} (l : Link i j w.2.val x) :
    Shown i U w ↔ InRow U w.1 x := by
  constructor
  · rintro ⟨y,r,t⟩
    rwa [l.unique w.2.property r]
  exact fun t => ⟨x,l,t⟩

theorem Keeps.seen (f : Keeps L P K R i U) (q : le (add R i) H)
    (lx : Live K i x) (w : Point L P) (row : Row T h j) (col : w.col = image T j (L.col w.time)) :
    InRow U w x ↔ U x (addr w.time j w.arg) := by
  refine ⟨?_,fun t => ⟨_,row,col,t⟩⟩
  rintro ⟨a,g,k,v⟩
  have r := (f.closed lx).rep q
  exact (r.test q w row col).mpr ((r.test q w g k).mp v)

theorem Keeps.hullAt (f : Keeps L P K R i U) (q : le (add R i) H)
    (lx : Live K i x) (w : Point L P) : InRow U w x ↔
      (hull L P q (U x)).holds w.arg w.col := by
  obtain ⟨j,row,col⟩ := w.src
  exact (f.seen q lx w row col).trans (((f.closed lx).rep q).test q w row col)

theorem Keeps.push (f : Keeps L P K R i U) (q : le (add R i) H)
    (lx : Live K i x) (ly : Live K i y) (p : Stack.Push i x y) (w : Point L P) :
    InRow U w x → InRow U w y := by
  rintro ⟨a,g,k,v⟩
  exact ⟨a,g,k,f _ _ lx ly p _ _ (self ⟨_,_,_,rfl,w.active q g k⟩ q) v⟩

theorem Keeps.travel (f : Keeps L P K R i U) (q : le (add R i) H)
    (lx : Live K i x) (w z : Point L P)
    (t : ∀ A : Prefix P (add R i), A.holds w.arg w.col → A.holds z.arg z.col) :
    InRow U w x → InRow U z x :=
  fun p => (f.hullAt q lx z).mpr (t _ ((f.hullAt q lx w).mp p))

def Keeps.test (f : Keeps L P K R i U) (q : le (add R i) H) (l : le i j) :
    Test (Space L P K j) where
  holds := Shown i U
  stable := by
    rintro n w z t ⟨x,a,k⟩
    obtain ⟨y,b⟩ := Stack.link l z.2.property
    have u := a.live w.2.property
    have v := b.live z.2.property
    have p := (Stack.ordered K j).walk (n := n) (x := w.2) (y := z.2) t.2
    exact ⟨y,b,f.push q u v (a.push b w.2.property z.2.property p) z.1
      (f.travel q u w.1 z.1 (fun A => (A.test L q).stable
        (w := w.1) (v := z.1) t.1) k)⟩
  cov := by
    rintro w z t ⟨x,a,k⟩
    obtain ⟨y,b⟩ := Stack.link l z.2.property
    have u := a.live w.2.property
    exact ⟨y,b,f.push q u (b.live z.2.property) (a.push b w.2.property z.2.property t.2) z.1
      (f.travel q u w.1 z.1 (fun A => (A.test L q).cov
        (w := w.1) (v := z.1) t.1) k)⟩

#print axioms Keeps.test
end LTF.TOP3.Command.Age.Matrix
