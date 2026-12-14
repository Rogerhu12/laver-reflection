import LTF.TOP3.CommandZF
import LTF.TOP3.NameSeparation
import LTF.TOP3.NameDouble
import LTF.TOP3.NameInfLaw
import LTF.TOP3.NameRegLaw

/-! All seven literal cases on the original tape are discharged.
Five are validated on the given sign table. Union and power are
excluded by the earlier segments in the original selected context. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.I.References LTF.B.HeadCheck
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v q z : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}

theorem literals (g : written L p v d) (hd : lt d H)
    (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
    (p₁ : lt (num 1) h) (no : ¬ (High.Contains d .union ∨ High.Contains d .power))
    (hit : Wire.Occurs d q (one 7 z)) (ok : Checked (singleton q (one 7 z)) q) :
    LTF.TOP3.Command.Valid (Test.top (frame L p d)) (signs L p v hd) (Wire.price q (one 7 z)) q ∨
      ZF.Variable q z := by
  have low := lt_of_lt_of_le (Wire.checkedLow ok) (belowHost hit)
  rcases ZF.narrow no hit ok with a|a|a|a|a|other
  · exact .inl (ZF.pay .ext 7 (by decide) low a (extensionality g hd f))
  · exact .inl (ZF.pay .empty 3 (by decide) low a (empty g hd f))
  · exact .inl (ZF.pay .pair 11 (by decide) low a (pairs g hd f))
  · exact .inl (ZF.pay .infinity 17 (by decide) low a (infinity g hd f p₁))
  · exact .inl (ZF.pay .foundation 8 (by decide) low a (regularity g hd f))
  · exact .inr other

#print axioms literals
end LTF.TOP3.Command.Names
