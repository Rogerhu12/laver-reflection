import LTF.TOP3.NameOrderCode

/-! Two-sided decisions on every finite-slot ordered pair and
entry of the fixed arithmetic translation. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem orderedAnswer {m : Nat} (i j k : Fin m)
    (a : Load w (num i.val) x) (b : Load w (num j.val) y) (c : Load w (num k.val) z)
    (hc : lt (num (B.ArithGraph.orderedPair i j k).body.code) d) :
    Out (signs L p v hd) (num (B.ArithGraph.orderedPair i j k).body.code) w
      (G.OP mem y z x) := by
  rw [labelOrdered] at hc ⊢
  exact orderedCore g hd f (spareSlots i j k) hc a b c

theorem entryAnswer {m : Nat} (i j k : Fin m)
    (a : Load w (num i.val) x) (b : Load w (num j.val) y) (c : Load w (num k.val) z)
    (hc : lt (num (B.ArithGraph.entry i j k).body.code) d) :
    Out (signs L p v hd) (num (B.ArithGraph.entry i j k).body.code) w
      (G.Reads mem x y z) := by
  rw [labelEntry] at hc ⊢
  have ne (v : Fin m) : (num v.val : M) ≠ num m := fun eq =>
    Nat.ne_of_lt v.isLt (num_inj.mp eq)
  exact entryCore g hd f (ne i) (ne j) (ne k)
    (spareSlots (Fin.last m) j.castSucc k.castSucc) hc a b c

#print axioms orderedAnswer
#print axioms entryAnswer
end LTF.TOP3.Command.Names
