import LTF.RULES.MatrixCheckedRank
import LTF.TOP3.MatrixInstance

/-! The original logical rows on the peak-height carrier. Every
rank bound comes from the actual checked conclusion and passes only
to its genuine subformulas. No bound for arbitrary unchecked rows is
assumed. The original sign table and temporal columns are unchanged. -/
namespace LTF.RULES.MatrixShortImmediate
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Syntax (peak)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l K R B v d a c u i j : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {e : Edit P} {atom : M → M → M → Prop}

variable (g : Lines L e atom K R B v d)
  (hi : le (add R (S (S (peak d)))) H)
  (two : le (num 2) (peak d))

include two in
private theorem positive : lt (num 0 : M) (peak d) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two

include hi in
private theorem room : le (add R (peak d)) H :=
  le_trans (add_le_add_left
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) R) hi

include g hi two

theorem indicated (w : StateAt L P K (peak d)) (low : lt (arrow a u) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a u)) :
    (Positive B v (arrow a u) w ↔ Negative B v a w ∨ Positive B v u w) ∧
    (Negative B v (arrow a u) w ↔ Positive B v a w ∧ Negative B v u w) :=
  g.joined w low (wideOf hi low) (MatrixCheckedRank.fits (positive two) bound)

theorem noBoth (f : Leaves L P atom K R d)
    (w : StateAt L P K (peak d)) (low : lt a d)
    (bound : MatrixCheckedRank.CodeBound (peak d) a) :
    Positive B v a w → Negative B v a w → False :=
  g.clash w f (room hi) low (MatrixCheckedRank.fits (positive two) bound)

variable (f : Leaves L P atom K R d) (w : StateAt L P K (peak d))
include f

theorem weakenAt (low : lt (arrow a (arrow u a)) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow a (arrow u a))) :
    ¬ Negative B v (arrow a (arrow u a)) w := by
  intro bad
  obtain ⟨yes,no⟩ := (indicated g hi two w low bound).2.mp bad
  exact noBoth g hi two f w (argL low) (argL bound) yes
    (((indicated g hi two w (argR low) (argR bound)).2.mp no).2)

theorem applyAt
    (low : lt (arrow (arrow a (arrow u c)) (arrow (arrow a u) (arrow a c))) d)
    (bound : MatrixCheckedRank.CodeBound (peak d)
      (arrow (arrow a (arrow u c)) (arrow (arrow a u) (arrow a c)))) :
    ¬ Negative B v
      (arrow (arrow a (arrow u c)) (arrow (arrow a u) (arrow a c))) w := by
  intro bad
  obtain ⟨p,q⟩ := (indicated g hi two w low bound).2.mp bad
  obtain ⟨r,s⟩ := (indicated g hi two w (argR low) (argR bound)).2.mp q
  obtain ⟨yes,no⟩ :=
    (indicated g hi two w (argR (argR low)) (argR (argR bound))).2.mp s
  have conflict := noBoth g hi two f w (argL (argL low)) (argL (argL bound)) yes
  have left := ((indicated g hi two w (argL low) (argL bound)).1.mp p).resolve_left conflict
  have right :=
    ((indicated g hi two w (argL (argR low)) (argL (argR bound))).1.mp r).resolve_left conflict
  have output :=
    ((indicated g hi two w (argR (argL low)) (argR (argL bound))).1.mp left).resolve_left
      (noBoth g hi two f w (argL (argR (argL low)))
        (argL (argR (argL bound))) right)
  exact noBoth g hi two f w (argR (argR (argL low)))
    (argR (argR (argL bound))) output no

theorem contraAt (low : lt (arrow (arrow (opposite u) (opposite a)) (arrow a u)) d)
    (bound : MatrixCheckedRank.CodeBound (peak d)
      (arrow (arrow (opposite u) (opposite a)) (arrow a u))) :
    ¬ Negative B v (arrow (arrow (opposite u) (opposite a)) (arrow a u)) w := by
  intro bad
  obtain ⟨p,q⟩ := (indicated g hi two w low bound).2.mp bad
  obtain ⟨yes,no⟩ := (indicated g hi two w (argR low) (argR bound)).2.mp q
  rcases (indicated g hi two w (argL low) (argL bound)).1.mp p with x | x
  · have lowNeg := argL (argL low)
    exact noBoth g hi two f w (argR (argR low)) (argR (argR bound))
      ((g.flipped w lowNeg (wideOf hi lowNeg)).2.mp x) no
  have lowNeg := argR (argL low)
  exact noBoth g hi two f w (argL (argR low)) (argL (argR bound)) yes
    ((g.flipped w lowNeg (wideOf hi lowNeg)).1.mp x)

theorem selfAt (low : lt (arrow (quant i a) a) d)
    (bound : MatrixCheckedRank.CodeBound (peak d) (arrow (quant i a) a)) :
    ¬ Negative B v (arrow (quant i a) a) w := by
  intro bad
  obtain ⟨yes,no⟩ := (indicated g hi two w low bound).2.mp bad
  have left := argL low
  exact noBoth g hi two f w left (argL bound) yes
    ((g.instanceAt w left (wideOf hi left)).mpr
      ⟨w,⟨⟨rfl,rfl,e.refl i w.1.arg⟩,rfl⟩,no⟩)

#print axioms indicated
#print axioms noBoth
#print axioms weakenAt
#print axioms applyAt
#print axioms contraAt
#print axioms selfAt
end LTF.RULES.MatrixShortImmediate
