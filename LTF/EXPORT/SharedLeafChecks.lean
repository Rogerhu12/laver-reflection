import LTF.EXPORT.SharedVariableNames
import LTF.EXPORT.SharedValueBounds
import LTF.EXPORT.SchemeBodyAlpha

/-! Readiness of the two leaf constructors using the unchanged checkers.
Only distinct variable names and the explicit numeral name bound remain. -/
namespace LTF.EXPORT.Shared.LeafChecks
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)

theorem «variable» {n : Nat} (r d : Nat) (i : Fin n) (z w : Nat)
    (az : Terms.argument r d i.val ≠ z)
    (aw : Terms.argument r d i.val ≠ w) (zw : z ≠ w) :
    Terms.ready r d (.var i) z w = true :=
  Variable.checkOfDistinct (Terms.argument r d i.val) z w az aw zw

theorem numeral {n : Nat} (r d k z w : Nat)
    (room : max z 1 + 12 ≤ w) :
    Terms.ready r d (.num k : Term n) z w = true :=
  Numerals.checkOfAllowed k z w
    (SchemeBody.Index.reversible (Numerals.formal k z) z w
      (Nat.le_trans (ValueBounds.numeralBound k z) room)).1

#print axioms «variable»
#print axioms numeral
end LTF.EXPORT.Shared.LeafChecks
