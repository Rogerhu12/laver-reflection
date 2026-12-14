import LTF.TOP3.NameAt

/-! The input used by the internal translator is slot zero.
Both clock bounds specialize from the arbitrary-slot result. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w z : World L p d}

theorem naturalLabel :
    (num (B.ArithGraph.natural (m := 1) 0).body.code : M) =
      quant (num 3) (naturalBody (num 0) (num 3) (num 4) (num 5) (num 7)) :=
  naturalCodeAt (m := 1) 0

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem naturalSmall (p₁ : lt (num 1) h)
    (hc : lt (num (B.ArithGraph.natural (m := 1) 0).body.code) d)
    (a : Load w (num 0) x) (e : (frame L p d).Step (num 15) w z) :
    ((∃ k, x = beta k) →
      (signs L p v hd (num (B.ArithGraph.natural (m := 1) 0).body.code)).pos z) ∧
    ((¬ ∃ k, x = beta k) →
      (signs L p v hd (num (B.ArithGraph.natural (m := 1) 0).body.code)).neg z) :=
  naturalForSmall g hd f p₁ (m := 1) 0 hc a e

theorem naturalG (p₁ : lt (num 1) h)
    (hc : lt (num (B.ArithGraph.natural (m := 1) 0).body.code) d)
    (a : Load w (num 0) x)
    (e : (frame L p d).Step (num (B.ArithGraph.natural (m := 1) 0).body.code) w z) :
    ((∃ k, x = beta k) →
      (signs L p v hd (num (B.ArithGraph.natural (m := 1) 0).body.code)).pos z) ∧
    ((¬ ∃ k, x = beta k) →
      (signs L p v hd (num (B.ArithGraph.natural (m := 1) 0).body.code)).neg z) :=
  naturalFor g hd f p₁ (m := 1) 0 hc a e

#print axioms naturalG
end LTF.TOP3.Command.Names
