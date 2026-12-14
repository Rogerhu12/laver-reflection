import LTF.EXPORT.SharedNodeCopy
import LTF.EXPORT.SharedPrimitiveChecks
import LTF.EXPORT.SharedValueBounds

/-! The original binary-node readiness check follows from small
allocator inequalities. Its graph, scope, copy and rollback fields
are all supplied by structural certificates. -/
namespace LTF.EXPORT.Shared.NodeReady
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)

private theorem operationTop {n : Nat} (k : Operations.Kind) (z : Nat) (t u : Term n) :
    ValueIndices.freshTop z (Terms.operation k t u) =
      max (ValueIndices.freshTop (z+1) t) (ValueIndices.freshTop (z+2) u) := by
  cases k <;> rfl

theorem ofRoom {n : Nat} (k : Operations.Kind) (r d : Nat) (t u : Term n) (z w : Nat)
    (low : d ≤ z)
    (room : ValueIndices.freshTop z (Terms.operation k t u) < r)
    (copyRoom : max (r+1) (2*ValueIndices.freshTop z (Terms.operation k t u)+66) ≤ w) :
    Terms.nodeReady k r d t u z w = true := by
  rw [operationTop] at room copyRoom
  have leftRoom : ValueIndices.freshTop (z+1) t < r :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room
  have rightRoom : ValueIndices.freshTop (z+2) u < r :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
  have first := ValueIndices.start_le (z+1) t
  have second := ValueIndices.start_le (z+2) u
  have high : r < w := by omega
  have margin : z+2 < r := by omega
  have primitiveRoom : 2*z+66 ≤ w := by omega
  have primitiveBound : (Primitive.formal k z).bound ≤ w :=
    Nat.le_trans (PrimitiveBounds.formalBound k z) primitiveRoom
  have leftBound : (formalValue r d t (z+1)).bound ≤ w :=
    Nat.le_trans (ValueBounds.formalBound r d t (z+1) (by omega)) (by omega)
  have rightBound : (formalValue r d u (z+2)).bound ≤ w :=
    Nat.le_trans (ValueBounds.formalBound r d u (z+2) (by omega)) (by omega)
  have primitive := Primitive.checkOfBound k z w (by omega) primitiveBound
  have contextFirst := Copies.contextOutside r d (z+1) (by omega) (by omega)
  have contextSecond := Copies.contextOutside r d (z+2) (by omega) (by omega)
  have total := NodeScope.totalCheck k r d t u z low leftRoom rightRoom
  have unique := NodeScope.uniqueCheck k r d t u z w low leftRoom rightRoom high
  have copy := NodeCopy.formalIndices k r d t u z w low leftRoom rightRoom high
    leftBound rightBound primitiveBound
  have allowed := CopyRollback.primitiveBackAllowed k z w primitiveRoom
  have restored := CopyRollback.primitiveOfRoom k z w primitiveRoom
  unfold Terms.nodeReady
  exact decide_eq_true ⟨primitive,contextFirst,contextSecond,total,unique,copy,
    allowed.1,allowed.2,restored⟩

#print axioms ofRoom
end LTF.EXPORT.Shared.NodeReady
