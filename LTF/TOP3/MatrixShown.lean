import LTF.TOP3.MatrixOppose
import LTF.TOP3.MatrixClosure

/-! A formula at a common world reads its own structural age by
projection. On overlaps both operands still use the same assignment
and a common row of the same trial. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable {u₀ : StateAt L P K j}

def Positive (B v c : M) (w : StateAt L P K j) :=
  Shown (Rank.yes c) (plus B v c) w

def Negative (B v c : M) (w : StateAt L P K j) :=
  Shown (Rank.no c) (minus B v c) w

def Small (j c : M) := le (Rank.yes c) j ∧ le (Rank.no c) j

theorem atIndex (f : Keeps L P K R i U) (q : le (add R i) H)
    (t : Link i j u₀.2.val x)
    (row : Row T h k) (col : u₀.1.col = image T k (L.col u₀.1.time)) :
    Shown i U u₀ ↔ U x (addr u₀.1.time k u₀.1.arg) :=
  (shownAt (w := u₀) t).trans (f.seen q (t.live u₀.2.property) u₀.1 row col)

theorem showOlder (f : Keeps L P K R i U) (q : le (add R i) H)
    (l : le i k) (t : Link k j u₀.2.val x)
    (row : Row T h a) (col : u₀.1.col = image T a (L.col u₀.1.time)) :
    Shown i U u₀ ↔ Earlier i k U x (addr u₀.1.time a u₀.1.arg) := by
  have v := t.live u₀.2.property
  obtain ⟨y,z⟩ := Stack.link l v
  exact (atIndex (u₀ := u₀) f q (z.join t) row col).trans (earlier v z).symm

theorem Shows.read (u : Shows L P K R i U V) (q : le (add R i) H)
    (t : Link i j u₀.2.val x)
    (row : Row T h k) (col : u₀.1.col = image T k (L.col u₀.1.time)) :
    Shown i U u₀ ↔ V x (addr u₀.1.time k u₀.1.arg) :=
  (atIndex (u₀ := u₀) u.1 q t row col).trans
    (u.2 _ _ (t.live u₀.2.property) ⟨_,_,_,rfl,u₀.1.active q row col⟩)

theorem Shows.same (u : Shows L P K R i U V) (q : le (add R i) H) :
    Shown i U u₀ ↔ Shown i V u₀ := by
  constructor
  · rintro ⟨x,t,a,g,c,h⟩
    exact ⟨x,t,a,g,c,(u.2 _ _ (t.live u₀.2.property)
      ⟨_,_,_,rfl,u₀.1.active q g c⟩).mp h⟩
  rintro ⟨x,t,a,g,c,h⟩
  exact ⟨x,t,a,g,c,(u.2 _ _ (t.live u₀.2.property)
    ⟨_,_,_,rfl,u₀.1.active q g c⟩).mpr h⟩

variable (g : Lines L e atom K R B v d) (w : StateAt L P K j)
include g

theorem Lines.flipped (c : lt (opposite a) d) (h : Wide R H (opposite a)) :
    (Positive B v (opposite a) w ↔ Negative B v a w) ∧
    (Negative B v (opposite a) w ↔ Positive B v a w) := by
  have l := g _ c
  have p : readYes L e atom K R B v (opposite a) = minus B v a := by
    funext x y
    apply propext
    rw [readYes,reverseCase]
  have q : readNo L e atom K R B v (opposite a) = plus B v a := by
    funext x y
    apply propext
    rw [readNo,reverseCase]
  unfold Positive Negative
  rw [l.1.same h.1,l.2.same h.2,p,q,(Rank.oppositeAt a).1,(Rank.oppositeAt a).2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Lines.joined (c : lt (arrow a b) d) (h : Wide R H (arrow a b)) (s : Small j (arrow a b)) :
    (Positive B v (arrow a b) w ↔ Negative B v a w ∨ Positive B v b w) ∧
    (Negative B v (arrow a b) w ↔ Positive B v a w ∧ Negative B v b w) := by
  have r := g _ c
  have l := g a (lt_trans (Height.left ..) c)
  have t := g b (lt_trans (Height.right ..) c)
  obtain ⟨y,f⟩ := Stack.link s.1 w.2.property
  obtain ⟨z,u⟩ := Stack.link s.2 w.2.property
  obtain ⟨k,row,col⟩ := w.1.src
  have p := (Rank.arrowAt a b).1.low
  have q := (Rank.arrowAt a b).2.low
  have low {i k : M} (v : le i k) := add_le_add_left v R
  unfold Positive Negative
  constructor
  · rw [r.1.read (u₀ := w) h.1 f row col,readYes,arrowCase,joinYes]
    exact (or_congr (showOlder (u₀ := w) l.2.1 (le_trans (low p.1) h.1) p.1 f row col)
      (showOlder (u₀ := w) t.1.1 (le_trans (low p.2) h.1) p.2 f row col)).symm
  rw [r.2.read (u₀ := w) h.2 u row col,readNo,arrowCase,joinNo]
  exact (and_congr (showOlder (u₀ := w) l.1.1 (le_trans (low q.1) h.2) q.1 u row col)
    (showOlder (u₀ := w) t.2.1 (le_trans (low q.2) h.2) q.2 u row col)).symm

#print axioms Lines.joined
end LTF.TOP3.Command.Age.Matrix
