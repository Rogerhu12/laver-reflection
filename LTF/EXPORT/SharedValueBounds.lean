import LTF.EXPORT.SharedValueIndices
import LTF.EXPORT.SharedTermFacts
import LTF.EXPORT.SharedPrimitiveBounds

/-! All-name bounds for the actual term compiler. These bounds include
its binder names and the arithmetic graph templates, not only free support.
The induction is on syntax and leaves the object-language numeral arbitrary. -/
namespace LTF.EXPORT.Shared.ValueBounds
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape
open Laver.Arith (Term)

/-- The alternating two-name numeral compiler has a bound independent
of the number of successor constructors. -/
theorem numeralBound (k z : Nat) :
    (OperationSyntax.numeral k z).bound ≤ max z 1 + 12 := by
  induction k generalizing z with
  | zero => exact Nat.le_trans (PrimitiveBounds.zeroBound z) (by omega)
  | succ k ih =>
    change max ((1-z)+1)
      (max (OperationSyntax.numeral k (1-z)).bound
        (OperationSyntax.successor (1-z) z).bound) ≤ max z 1 + 12
    have child := ih (1-z)
    have step := PrimitiveBounds.successorBound (1-z) z
    have small : 1-z ≤ 1 := Nat.sub_le 1 z
    omega

private theorem nodeBound {x y b : Nat} {p q g : Formula}
    (hx : x < b) (hy : y < b)
    (hp : p.bound ≤ b) (hq : q.bound ≤ b) (hg : g.bound ≤ b) :
    (Binary.node x y p q g).bound ≤ b := by
  change max (x+1) (max (y+1) (max p.bound (max q.bound g.bound))) ≤ b
  omega

private theorem operationBound {n : Nat} (k : Operations.Kind)
    (r d : Nat) (t u : Term n) (z : Nat)
    (left : (formalValue r d t (z+1)).bound ≤
      max (r+1) (2*ValueIndices.freshTop (z+1) t+66))
    (right : (formalValue r d u (z+2)).bound ≤
      max (r+1) (2*ValueIndices.freshTop (z+2) u+66)) :
    (formalValue r d (Terms.operation k t u) z).bound ≤
      max (r+1) (2*max (ValueIndices.freshTop (z+1) t)
        (ValueIndices.freshTop (z+2) u)+66) := by
  have first := ValueIndices.start_le (z+1) t
  have second := ValueIndices.start_le (z+2) u
  have primitive := PrimitiveBounds.formalBound k z
  rw [Terms.formalOperation]
  apply nodeBound (by omega) (by omega)
  · exact Nat.le_trans left (by omega)
  · exact Nat.le_trans right (by omega)
  · exact Nat.le_trans primitive (by omega)

/-- A bound on every name in the original formal value, including binders.
The only context condition is that the output follows the old variables. -/
theorem formalBound {n : Nat} (r d : Nat) (t : Term n) (z : Nat)
    (low : d ≤ z) :
    (formalValue r d t z).bound ≤
      max (r+1) (2*ValueIndices.freshTop z t+66) := by
  induction t generalizing z with
  | var i =>
    change max (if i.val < d then d-1-i.val else r) z + 1 ≤
      max (r+1) (2*z+66)
    by_cases old : i.val < d
    · rw [if_pos old]
      omega
    · rw [if_neg old]
      omega
  | num k =>
    exact Nat.le_trans (numeralBound k z) (by
      change max z 1 + 12 ≤ max (r+1) (2*z+66)
      omega)
  | add t u ih jh =>
    exact operationBound .plus r d t u z
      (ih (z+1) (by omega)) (jh (z+2) (by omega))
  | mul t u ih jh =>
    exact operationBound .times r d t u z
      (ih (z+1) (by omega)) (jh (z+2) (by omega))
  | pow t u ih jh =>
    exact operationBound .power r d t u z
      (ih (z+1) (by omega)) (jh (z+2) (by omega))

#print axioms numeralBound
#print axioms formalBound
end LTF.EXPORT.Shared.ValueBounds
