import LTF.TOP3.NamePairsTrial

/-! Positive answer on the original finite-slot pairsOnly formula. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}
variable {c e o : M} {F : M → M}
namespace Recursion

theorem onlyLabel {m : Nat} (i j : Fin m) :
    (num (B.ArithGraph.pairsOnly i j).body.code : M) =
      onlyCode (num i.val) (num j.val) (num m) (num (m+1)) (num (m+2))
        (num (B.ArithGraph.natural (Fin.last (m+2))).body.code)
        (num (B.ArithGraph.orderedPair (B.ArithGraph.u₂ (Fin.last m))
          (B.ArithGraph.u (Fin.last (m+1))) (Fin.last (m+2))).body.code) := by
  simp only [B.ArithGraph.pairsOnly,totalAll,totalArrow,labelMem,
    labelExists,labelConj,totalIndex] <;> rfl

theorem onlySlots {m : Nat} (i j : Fin m) :
    OnlySlots (num i.val : M) (num j.val) (num m) (num (m+1)) (num (m+2)) := by
  have ne {a b : Nat} (n : a ≠ b) : (num a : M) ≠ num b := fun e => n (num_inj.mp e)
  constructor <;> apply ne <;> omega

end Recursion

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem pairsYes (p₁ : lt (num 1) h) {m : Nat} (i j : Fin m)
    (a : Load w (num i.val) c) (b : Load w (num j.val) (beta k))
    (tab : Recursion.TableOf F k c)
    (hc : lt (num (B.ArithGraph.pairsOnly i j).body.code) d)
    (step : (frame L p d).Step (num (B.ArithGraph.pairsOnly i j).body.code) w v') :
    (signs L p v hd (num (B.ArithGraph.pairsOnly i j).body.code)).pos v' := by
  rw [Recursion.onlyLabel] at hc step ⊢
  exact Recursion.onlyCore g hd f (Recursion.onlySlots i j)
    (Recursion.numericalKey g hd f p₁ (Fin.last (m+2)))
    (Recursion.orderedKeyAt g hd f (B.ArithGraph.u₂ (Fin.last m))
      (B.ArithGraph.u (Fin.last (m+1))) (Fin.last (m+2)))
    a b tab hc step

#print axioms pairsYes
end LTF.TOP3.Command.Names
