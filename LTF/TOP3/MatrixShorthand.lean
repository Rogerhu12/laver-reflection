import LTF.TOP3.MatrixImmediate
import LTF.TOP3.CommandEx

/-! Direct readings of the syntactic abbreviations. A positive
existential returns an actual updated assignment. A negative
existential need only exclude such witnesses. -/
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
  (w : StateAt L P K (S (peak d)))
include g hi

theorem negAt (low : lt (opposite a) d) :
    (Positive B v (opposite a) w ↔ Negative B v a w) ∧
    (Negative B v (opposite a) w ↔ Positive B v a w) :=
  g.flipped w low (wideOf hi low)

theorem conjoined (low : lt (conj a u) d) :
    (Positive B v (conj a u) w ↔ Positive B v a w ∧ Positive B v u w) ∧
    (Negative B v (conj a u) w ↔ Negative B v a w ∨ Negative B v u w) := by
  have h := g.negAt hi w low
  have k := g.indicated hi w (insideNeg low)
  have r := g.negAt hi w (argR (insideNeg low))
  exact ⟨h.1.trans (k.2.trans (and_congr Iff.rfl r.2)),
    h.2.trans (k.1.trans (or_congr Iff.rfl r.1))⟩

theorem disjoined (low : lt (disj a u) d) :
    (Positive B v (disj a u) w ↔ Positive B v a w ∨ Positive B v u w) ∧
    (Negative B v (disj a u) w ↔ Negative B v a w ∧ Negative B v u w) := by
  have h := g.indicated hi w low
  have k := g.negAt hi w (argL low)
  exact ⟨h.1.trans (or_congr k.2 Iff.rfl),h.2.trans (and_congr k.1 Iff.rfl)⟩

theorem iffParts (low : lt (iffC a u) d) :
    (Positive B v (iffC a u) w ↔
      (Negative B v a w ∨ Positive B v u w) ∧ (Negative B v u w ∨ Positive B v a w)) ∧
    (Negative B v (iffC a u) w ↔
      (Positive B v a w ∧ Negative B v u w) ∨ (Positive B v u w ∧ Negative B v a w)) := by
  have h := g.conjoined hi w low
  have p := g.indicated hi w (conjLow low).1
  have q := g.indicated hi w (conjLow low).2
  exact ⟨h.1.trans (and_congr p.1 q.1),h.2.trans (or_congr p.2 q.2)⟩

theorem allAt (low : lt (quant i a) d) :
    Negative B v (quant i a) w ↔ ∃ z, Update e i w z ∧ Negative B v a z :=
  g.instanceAt w low (wideOf hi low)

theorem existsAt (low : lt (existsC i a) d) :
    Positive B v (existsC i a) w ↔ ∃ z, Update e i w z ∧ Positive B v a z := by
  apply ((g.negAt hi w low).1.trans (g.allAt hi w (insideNeg low))).trans
  exact exists_congr fun z => and_congr Iff.rfl (g.negAt hi z (subLow (insideNeg low))).2

theorem iffAt (f : Leaves L P atom K R d) (low : lt (iffC a u) d) :
    (Positive B v (iffC a u) w ↔
      (Positive B v a w ∧ Positive B v u w) ∨ (Negative B v a w ∧ Negative B v u w)) ∧
    (Negative B v (iffC a u) w ↔
      (Positive B v a w ∧ Negative B v u w) ∨ (Positive B v u w ∧ Negative B v a w)) := by
  have t := g.iffParts hi w low
  refine ⟨t.1.trans ?_,t.2⟩
  constructor
  · rintro ⟨h|h,k⟩
    · exact .inr ⟨h,k.resolve_right (fun r => g.noBoth hi f w (iffLow low).1 r h)⟩
    exact .inl ⟨k.resolve_left (g.noBoth hi f w (iffLow low).2 h),h⟩
  rintro (⟨p,q⟩|⟨p,q⟩)
  · exact ⟨.inr q,.inr p⟩
  exact ⟨.inl p,.inl q⟩

theorem allHolds (f : Leaves L P atom K R d) (low : lt (quant i a) d)
    (yes : Positive B v (quant i a) w) (u : Update e i w z) :
    ¬ Negative B v a z :=
  fun no => g.noBoth hi f w low yes ((g.allAt hi w low).mpr ⟨z,u,no⟩)

theorem existsFails (f : Leaves L P atom K R d) (low : lt (existsC i a) d)
    (no : Negative B v (existsC i a) w) (u : Update e i w z) :
    ¬ Positive B v a z :=
  fun yes => g.noBoth hi f w low ((g.existsAt hi w low).mpr ⟨z,u,yes⟩) no

end Lines
#print axioms Lines.iffAt
#print axioms Lines.existsAt
end LTF.TOP3.Command.Age.Matrix