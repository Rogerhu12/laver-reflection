import LTF.TOP3.MatrixRefl
import LTF.TOP3.CommandEx

/-!
# Introducing a quantified sign on the actual dynamic matrix

One step provides a positive universal when every edited
counterexample on a moved start would lose the remaining interval.
For an existential a prescribed edit and a positive body at the
edited endpoint already contradict a negative sign at the start.
-/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k x y a z n u v l H X K B d R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l}
  {atom : M → M → M → Prop} {e : Edit P}
  {w o w' o' : StateAt L P K (S (peak d))}

variable (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
include g hi

theorem Lines.allAfter (lo : lt (quant i a) d)
    (step : (Space L P K (S (peak d))).Step (S n) w o)
    (test : ∀ r s t : StateAt L P K (S (peak d)),
      (Space L P K (S (peak d))).Move w r →
      (Space L P K (S (peak d))).Step n r t →
      Update e i r s → Negative B v a s → False) :
    Positive B v (quant i a) o := by
  have q := wideOf hi lo
  have h := q.2
  rw [(Rank.universalAt i a).2] at h
  have f := (g a (subLow lo)).2.1.counter h e i
  have bound := q.1
  rw [(Rank.universalAt i a).1,add_succ] at bound
  have width := (Rank.fits lo).1
  rw [(Rank.universalAt i a).1] at width
  apply (g.universal o lo q).1.mpr
  apply Classical.byContradiction
  intro no
  obtain ⟨u,t,x,y,m,p,b,c,bad⟩ := (f.denied bound width).shorten
    (n := n) (m := n) (w := w.1) (z := o.1) (x := w.2) (y := o.2) step.1 step.2 no
  let r : StateAt L P K (S (peak d)) := (u,x)
  have neg := (g.universal r lo q).2.mpr bad
  obtain ⟨s,change,wrong⟩ := (g.instanceAt r lo q).mp neg
  exact test r s (t,y) ⟨m,b⟩ ⟨p,c⟩ change wrong

theorem Lines.byWitness (leaves : Leaves L P atom K R d)
    (lo : lt (existsC i a) d)
    (step : (Space L P K (S (peak d))).Step n w o)
    (edit : Update e i o o') (yes : Positive B v a o') :
    ¬ Negative B v (existsC i a) w := by
  intro bad
  have inner := insideNeg lo
  have low := subLow inner
  have size : le (add R (S (peak d))) H :=
    le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) _) hi
  have pos := (g.flipped w lo (wideOf hi lo)).2.mp bad
  have hold := (Further.step size step).carry size (g _ inner).1.1 (Rank.fits inner).1 pos
  apply g.noBoth hi leaves o inner hold
  apply (g.instanceAt o inner (wideOf hi inner)).mpr
  exact ⟨o',edit,(g.flipped o' low (wideOf hi low)).2.mpr yes⟩

#print axioms Lines.allAfter
#print axioms Lines.byWitness
end LTF.TOP3.Command.Age.Matrix