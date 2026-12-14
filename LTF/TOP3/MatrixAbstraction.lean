import LTF.TOP3.MatrixLabels

/-! Failure at the endpoint of a universal observation is
witnessed by a move on the initial column, one update there
and the remaining interval on that new assignment. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Live Link)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l i j a b x y m n K R B v d X k c u : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {F : M → M → Prop} {U V U' V' : M → M → Prop}
  {e : Edit P} {atom : M → M → M → Prop}


open Syntax (peak)
variable {w z w' z' : StateAt L P K (S (peak d))}

namespace Lines
variable (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
include g hi

theorem forwardPos (low : lt a d) (t : Further R w z) :
    Positive B v a w → Positive B v a z :=
  t.carry (le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi)
    (g _ low).1.1 (Rank.fits low).1

theorem forwardNeg (low : lt a d) (t : Further R w z) :
    Negative B v a w → Negative B v a z :=
  t.carry (le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi)
    (g _ low).2.1 (Rank.fits low).2

theorem advancePos (low : lt a d) (t : (Space L P K (S (peak d))).Step n w z) :
    Positive B v a w → Positive B v a z :=
  g.forwardPos hi low (Further.step
    (le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi) t)

theorem advanceNeg (low : lt a d) (t : (Space L P K (S (peak d))).Step n w z) :
    Negative B v a w → Negative B v a z :=
  g.forwardNeg hi low (Further.step
    (le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi) t)

theorem openAll (low : lt (quant i a) d)
    (step : (Space L P K (S (peak d))).Step (S n) w z)
    (no : ¬ Positive B v (quant i a) z) :
    ∃ u y t, (Space L P K (S (peak d))).Move w u ∧
      Update e i u y ∧ (Space L P K (S (peak d))).Step n y t ∧ Negative B v a y := by
  have l := (Rank.fits low).1
  rw [(Rank.universalAt i a).1] at l
  have tight := wideOf hi low
  have high := tight.1
  rw [(Rank.universalAt i a).1,add_succ] at high
  have edge := (g _ (subLow low)).2.1.counter
    (le_trans (le_of_lt (lt_succ_self _)) high) e i
  have deny := fun h => no ((g.universal z low tight).1.mpr h)
  obtain ⟨u,t,x,y,m,p,f,q,r⟩ := (edge.denied high l).shorten
    (n := n) (m := n) (w := w.1) (z := z.1) (x := w.2) (y := z.2) step.1 step.2 deny
  have fail := (g.universal (u,x) low tight).2.mpr r
  obtain ⟨s,update,neg⟩ := (g.allAt hi (u,x) low).mp fail
  have path : (Space L P K (S (peak d))).Step n (u,x) (t,y) := ⟨p,q⟩
  obtain ⟨v,h,_⟩ := update.lift path
  exact ⟨(u,x),s,v,⟨m,f⟩,update,h,neg⟩

theorem openExists (low : lt (existsC i a) d)
    (step : (Space L P K (S (peak d))).Step (S n) w z)
    (no : ¬ Negative B v (existsC i a) z) :
    ∃ u y t, (Space L P K (S (peak d))).Move w u ∧
      Update e i u y ∧ (Space L P K (S (peak d))).Step n y t ∧ Positive B v a y := by
  have h := fun yes => no ((g.negAt hi z low).2.mpr yes)
  obtain ⟨u,y,t,m,k,p,r⟩ := g.openAll hi (insideNeg low) step h
  exact ⟨u,y,t,m,k,p,(g.negAt hi y (subLow (insideNeg low))).2.mp r⟩

end Lines

#print axioms Lines.openAll
#print axioms Lines.openExists
end LTF.TOP3.Command.Age.Matrix