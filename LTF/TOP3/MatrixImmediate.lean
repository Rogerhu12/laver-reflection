import LTF.TOP3.MatrixRates
import LTF.TOP3.MatrixAligned

/-! Contradictory propositional readings already coincide at the
current state. Each use of implication keeps its own original code. -/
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

namespace Lines

theorem indicated (g : Lines L e atom K R B v d)
    (hi : le (add R (S (S (peak d)))) H)
    (w : StateAt L P K (S (peak d))) (low : lt (arrow a u) d) :
    (Positive B v (arrow a u) w ↔ Negative B v a w ∨ Positive B v u w) ∧
    (Negative B v (arrow a u) w ↔ Positive B v a w ∧ Negative B v u w) :=
  g.joined w low (wideOf hi low) (Rank.fits low)

theorem noBoth (g : Lines L e atom K R B v d)
    (hi : le (add R (S (S (peak d)))) H) (f : Leaves L P atom K R d)
    (w : StateAt L P K (S (peak d))) (low : lt a d) :
    Positive B v a w → Negative B v a w → False :=
  g.clash w f (le_trans (add_le_add_left (le_of_lt (lt_succ_self _)) R) hi) low (Rank.fits low)

variable (g : Lines L e atom K R B v d) (hi : le (add R (S (S (peak d)))) H)
  (f : Leaves L P atom K R d) (w : StateAt L P K (S (peak d)))
include g hi f

theorem weakenAt (low : lt (arrow a (arrow u a)) d) :
    ¬ Negative B v (arrow a (arrow u a)) w := by
  intro h
  obtain ⟨p,q⟩ := (g.indicated hi w low).2.mp h
  exact g.noBoth hi f w (argL low) p (((g.indicated hi w (argR low)).2.mp q).2)

theorem applyAt (low : lt (arrow (arrow a (arrow u c)) (arrow (arrow a u) (arrow a c))) d) :
    ¬ Negative B v (arrow (arrow a (arrow u c)) (arrow (arrow a u) (arrow a c))) w := by
  intro h
  obtain ⟨p,q⟩ := (g.indicated hi w low).2.mp h
  obtain ⟨r,s⟩ := (g.indicated hi w (argR low)).2.mp q
  obtain ⟨yes,no⟩ := (g.indicated hi w (argR (argR low))).2.mp s
  have m := g.noBoth hi f w (argL (argL low)) yes
  have left := ((g.indicated hi w (argL low)).1.mp p).resolve_left m
  have right := ((g.indicated hi w (argL (argR low))).1.mp r).resolve_left m
  have out := ((g.indicated hi w (argR (argL low))).1.mp left).resolve_left
    (g.noBoth hi f w (argL (argR (argL low))) right)
  exact g.noBoth hi f w (argR (argR (argL low))) out no

theorem contraAt (low : lt (arrow (arrow (opposite u) (opposite a)) (arrow a u)) d) :
    ¬ Negative B v (arrow (arrow (opposite u) (opposite a)) (arrow a u)) w := by
  intro h
  obtain ⟨p,q⟩ := (g.indicated hi w low).2.mp h
  obtain ⟨yes,no⟩ := (g.indicated hi w (argR low)).2.mp q
  rcases (g.indicated hi w (argL low)).1.mp p with x|x
  · have l := argL (argL low)
    exact g.noBoth hi f w (argR (argR low)) ((g.flipped w l (wideOf hi l)).2.mp x) no
  have l := argR (argL low)
  exact g.noBoth hi f w (argL (argR low)) yes ((g.flipped w l (wideOf hi l)).1.mp x)

theorem selfAt (low : lt (arrow (quant i a) a) d) :
    ¬ Negative B v (arrow (quant i a) a) w := by
  intro h
  obtain ⟨yes,no⟩ := (g.indicated hi w low).2.mp h
  have l := argL low
  exact g.noBoth hi f w l yes ((g.instanceAt w l (wideOf hi l)).mpr
    ⟨w,⟨⟨rfl,rfl,e.refl i w.1.arg⟩,rfl⟩,no⟩)

end Lines
#print axioms Lines.applyAt
#print axioms Lines.contraAt
end LTF.TOP3.Command.Age.Matrix
