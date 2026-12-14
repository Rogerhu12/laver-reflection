import LTF.TOP3.MatrixShown

/-! The negative universal sign chooses a new assignment with
exactly the same age. The positive universal sign is its rejection. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)


variable (g : Lines L e atom K R B v d) (w : StateAt L P K j)

def Update (e : Edit P) (k : M) (w z : StateAt L P K j) :=
  e.under k w.1 z.1 ∧ w.2 = z.2

theorem Keeps.update (f : Keeps L P K R i U) (q : le (add R i) H) :
    Shown i (Matrix.counter L e R i k U) w ↔
      ∃ z, Update e k w z ∧ Shown i U z := by
  constructor
  · rintro ⟨x,t,r,row,col,yes⟩
    have a := (f.closed (t.live w.2.property)).rep q
    have hit := ((a.project e k).test q w.1 row col).mp yes
    obtain ⟨z,b,_,u⟩ := (e.projected k _ L q w.1).mp hit
    exact ⟨(z,w.2),⟨b,rfl⟩,x,t,(f.hullAt q (t.live w.2.property) z).mpr u⟩
  rintro ⟨z,⟨b,h⟩,x,t,yes⟩
  have l := t.live z.2.property
  have a := (f.closed l).rep q
  have p := (e.projected k (hull L P q (U x)) L q w.1).mpr
    ⟨z.1,b,trivial,(f.hullAt q l z.1).mp yes⟩
  obtain ⟨r,row,col⟩ := w.1.src
  rw [← h] at t
  exact ⟨x,t,r,row,col,((a.project e k).test q w.1 row col).mpr p⟩

include g

theorem Lines.universal (c : lt (quant i a) d) (h : Wide R H (quant i a)) :
    (Positive B v (quant i a) w ↔ Shown (S (Rank.no a)) (bindYes L e K R B v i a) w) ∧
    (Negative B v (quant i a) w ↔ Shown (Rank.no a) (bindNo L e R B v i a) w) := by
  have t := g _ c
  have pos : readYes L e atom K R B v (quant i a) = bindYes L e K R B v i a := by
    funext x y
    apply propext
    rw [readYes,quantCase]
  have neg : readNo L e atom K R B v (quant i a) = bindNo L e R B v i a := by
    funext x y
    apply propext
    rw [readNo,quantCase]
  unfold Positive Negative
  rw [t.1.same h.1,t.2.same h.2,pos,neg,(Rank.universalAt i a).1,(Rank.universalAt i a).2]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Lines.instanceAt (c : lt (quant i a) d) (h : Wide R H (quant i a)) :
    Negative B v (quant i a) w ↔ ∃ z, Update e i w z ∧ Negative B v a z := by
  have t := h.2
  rw [(Rank.universalAt i a).2] at t
  exact (g.universal w c h).2.trans
    (Keeps.update w (g _ (lt_trans (Height.sub ..) c)).2.1 t)

theorem Lines.atomic (c : lt a d) (h : Wide R H a) (t : ¬ Height.Nonleaf a) :
    (Positive B v a w ↔ Shown (num 0) (atom a) w) ∧
    (Negative B v a w ↔ Shown (S (num 0)) (deny L P K R (num 0) (atom a)) w) := by
  have u := g _ c
  have pos : readYes L e atom K R B v a = atom a := by
    funext x y
    apply propext
    rw [readYes,leafCase _ _ _ _ t]
  have neg : readNo L e atom K R B v a = deny L P K R (num 0) (atom a) := by
    funext x y
    apply propext
    rw [readNo,leafCase _ _ _ _ t]
  unfold Positive Negative
  rw [u.1.same h.1,u.2.same h.2,pos,neg,(Rank.leafAt t).1,(Rank.leafAt t).2,numeral 0]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms Lines.instanceAt
#print axioms Lines.atomic
end LTF.TOP3.Command.Age.Matrix
