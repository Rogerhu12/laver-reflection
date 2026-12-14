import LTF.TOP3.MatrixRead
import LTF.TOP3.RankCost

/-! A completed pair of signs remains true when its age, its
parameters or the row of its trial is moved. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}

variable {B : M} {atom : M → M → M → Prop}
open Relative.Assembly (cell)

theorem closedNext (g : Lines L e atom K R B v d) (w : Wide R H d)
    (a : ¬ Height.Nonleaf d → Keeps L P K R (num 0) (atom d)) :
    Keeps L P K R (Rank.yes d) (readYes L e atom K R B v d) ∧
    Keeps L P K R (Rank.no d) (readNo L e atom K R B v d) := by
  have left := w.1
  have right := w.2
  by_cases h : Height.Nonleaf d
  · rcases h with ⟨c,rfl⟩|⟨c,b,rfl⟩|⟨i,c,rfl⟩
    · have t := g c (Height.negSmall c)
      have z := Rank.oppositeAt c
      have pos : readYes L e atom K R B v (opposite c) = minus B v c := by
        funext x y
        apply propext
        rw [readYes,reverseCase]
      have neg : readNo L e atom K R B v (opposite c) = plus B v c := by
        funext x y
        apply propext
        rw [readNo,reverseCase]
      rw [pos,neg,z.1,z.2]
      exact ⟨t.2.1,t.1.1⟩
    · have f := g c (Height.left ..)
      have t := g b (Height.right ..)
      have l := (Rank.arrowAt c b).1.low
      have r := (Rank.arrowAt c b).2.low
      refine ⟨?_,?_⟩
      · have eq : readYes L e atom K R B v (arrow c b) =
            joinYes B v c b (Rank.yes (arrow c b)) := by
          funext x y
          apply propext
          rw [readYes,arrowCase]
        rw [eq]
        exact (f.2.1.earlier l.1 left).either (t.1.1.earlier l.2 left)
      have eq : readNo L e atom K R B v (arrow c b) =
          joinNo B v c b (Rank.no (arrow c b)) := by
        funext x y
        apply propext
        rw [readNo,arrowCase]
      rw [eq]
      exact (f.1.1.earlier r.1 right).both (t.2.1.earlier r.2 right)
    have t := g c (Height.sub ..)
    have l := Rank.universalAt i c
    have pos : readYes L e atom K R B v (quant i c) = bindYes L e K R B v i c := by
      funext x y
      apply propext
      rw [readYes,quantCase]
    have neg : readNo L e atom K R B v (quant i c) = bindNo L e R B v i c := by
      funext x y
      apply propext
      rw [readNo,quantCase]
    rw [l.1,add_succ] at left
    rw [l.2] at right
    rw [pos,neg,l.1,l.2]
    have z := t.2.1.counter right e i
    exact ⟨z.deny left,z⟩
  have v₀ := a h
  have z := Rank.leafAt h
  have pos : readYes L e atom K R B v d = atom d := by
    funext x y
    apply propext
    rw [readYes,leafCase _ _ _ _ h]
  have neg : readNo L e atom K R B v d = deny L P K R (num 0) (atom d) := by
    funext x y
    apply propext
    rw [readNo,leafCase _ _ _ _ h]
  rw [z.2,numeral 0,add_succ] at right
  rw [pos,neg,z.1,z.2,numeral 0]
  exact ⟨v₀,v₀.deny right⟩

#print axioms closedNext
end LTF.TOP3.Command.Age.Matrix
