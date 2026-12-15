import LTF.EXPORT.SharedPrimitiveBounds
import LTF.EXPORT.SchemeBodyAlpha

/-! Literal rollback of the two copied operand names. The output name
stays changed, and no comparison of bound-name indices is used. -/
namespace LTF.EXPORT.Shared.CopyRollback
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private theorem commuteName (v x a y b : Nat)
    (xy : x ≠ y) (ay : a ≠ y) (bx : b ≠ x) :
    (if (if v = x then a else v) = y then b else (if v = x then a else v)) =
      (if (if v = y then b else v) = x then a else (if v = y then b else v)) := by
  by_cases hx : v = x
  · subst v
    simp [xy,ay]
  · by_cases hy : v = y
    · subst v
      simp [hx,bx]
    · simp [hx,hy]

/-- Independent literal changes commute, including beneath binders. -/
theorem commute (p : Formula) (x a y b : Nat)
    (xy : x ≠ y) (ay : a ≠ y) (bx : b ≠ x) :
    (p.change x a).change y b = (p.change y b).change x a := by
  induction p with
  | eq i j | mem i j =>
    simp only [Formula.change]
    rw [commuteName i x a y b xy ay bx,commuteName j x a y b xy ay bx]
  | neg p ih => exact congrArg neg ih
  | imp p q ih jh => simp only [Formula.change,ih,jh]
  | all i p ih =>
    by_cases hx : i = x <;> by_cases hy : i = y <;>
      simp [Formula.change,hx,hy,ih]

/-- Roll back both input names while keeping the original output change. -/
theorem restore (p : Formula) (z w : Nat)
    (fresh : p.bound ≤ w) (room : z+2 < w) :
    (((((p.change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).change (w+2) (z+2)) = p.change z w := by
  have first := (SchemeBody.Index.reversible p (z+1) (w+1) (by omega)).2.2
  have second := (SchemeBody.Index.reversible p (z+2) (w+2) (by omega)).2.2
  calc
    (((((p.change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).change (w+2) (z+2)) =
        ((((p.change (z+1) (w+1)).change (z+2) (w+2)).change (w+1) (z+1)).change
          z w).change (w+2) (z+2) :=
      congrArg (fun q : Formula => q.change (w+2) (z+2))
        (commute ((p.change (z+1) (w+1)).change (z+2) (w+2))
          z w (w+1) (z+1) (by omega) (by omega) (by omega))
    _ = ((((p.change (z+1) (w+1)).change (w+1) (z+1)).change (z+2) (w+2)).change
          z w).change (w+2) (z+2) := by
      rw [commute (p.change (z+1) (w+1))
        (z+2) (w+2) (w+1) (z+1) (by omega) (by omega) (by omega)]
    _ = ((p.change (z+2) (w+2)).change z w).change (w+2) (z+2) := by rw [first]
    _ = ((p.change (z+2) (w+2)).change (w+2) (z+2)).change z w :=
      commute (p.change (z+2) (w+2)) z w (w+2) (z+2)
        (by omega) (by omega) (by omega)
    _ = p.change z w := by rw [second]

theorem primitive (k : Operations.Kind) (z w : Nat)
    (fresh : (Primitive.formal k z).bound ≤ w) (room : z+2 < w) :
    (((((Primitive.formal k z).change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).change (w+2) (z+2) = (Primitive.formal k z).change z w :=
  restore (Primitive.formal k z) z w fresh room

/-- The only remaining condition for an actual primitive graph is a small
inequality of its allocator names. -/
theorem primitiveOfRoom (k : Operations.Kind) (z w : Nat)
    (room : 2*z+66 ≤ w) :
    (((((Primitive.formal k z).change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).change (w+2) (z+2) = (Primitive.formal k z).change z w :=
  primitive k z w (Nat.le_trans (PrimitiveBounds.formalBound k z) room) (by omega)

/-- The same structural bound discharges the real free-for test. -/
theorem primitiveAllowed (k : Operations.Kind) (z w i : Nat)
    (room : 2*z+66 ≤ w) : (Primitive.formal k z).allowed i w = true :=
  (SchemeBody.Index.reversible (Primitive.formal k z) i w
    (Nat.le_trans (PrimitiveBounds.formalBound k z) room)).1


private theorem occursOther {p : Formula} {i x y : Nat}
    (ix : i ≠ x) (iy : i ≠ y) :
    (p.change x y).occurs i = p.occurs i := by
  induction p with
  | eq a b | mem a b =>
    have missX : (i == x) = false := by simp [ix]
    have missY : (i == y) = false := by simp [iy]
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [Formula.change,Formula.occurs,ha,hb,missX,missY]
  | neg p ih => exact ih
  | imp p q ih jh => simp only [Formula.change,Formula.occurs,ih,jh]
  | all a p ih =>
    by_cases ha : a = x
    · simp only [Formula.change,if_pos ha]
    · simp only [Formula.change,if_neg ha,Formula.occurs,ih]

/-- A change that neither replaces nor introduces the tested source name
preserves its complete free-for test, with the original binders. -/
theorem allowedChange (p : Formula) (x y i j : Nat)
    (ix : i ≠ x) (iy : i ≠ y) :
    (p.change x y).allowed i j = p.allowed i j := by
  induction p with
  | eq a b | mem a b => rfl
  | neg p ih => exact ih
  | imp p q ih jh => simp only [Formula.change,Formula.allowed,ih,jh]
  | all a p ih =>
    by_cases ha : a = x
    · simp only [Formula.change,if_pos ha]
    · simp only [Formula.change,if_neg ha,Formula.allowed,ih,
        occursOther (p := p) ix iy]

/-- Both actual reverse replacements are free for their source names. -/
theorem restoreAllowed (p : Formula) (z w : Nat)
    (fresh : p.bound ≤ w) (room : z+2 < w) :
    (((p.change (z+1) (w+1)).change (z+2) (w+2)).change z w).allowed (w+1) (z+1) = true ∧
    ((((p.change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).allowed (w+2) (z+2) = true := by
  have first := (SchemeBody.Index.reversible p (z+1) (w+1) (by omega)).2.1
  have afterFirst : (p.change (z+1) (w+1)).bound ≤ w+2 :=
    PrimitiveBounds.changeBound p (z+1) (w+1) (w+2) (by omega) (by omega)
  have second := (SchemeBody.Index.reversible (p.change (z+1) (w+1))
    (z+2) (w+2) afterFirst).2.1
  constructor
  · rw [allowedChange ((p.change (z+1) (w+1)).change (z+2) (w+2))
      z w (w+1) (z+1) (by omega) (by omega)]
    rw [allowedChange (p.change (z+1) (w+1))
      (z+2) (w+2) (w+1) (z+1) (by omega) (by omega)]
    exact first
  · rw [allowedChange (((p.change (z+1) (w+1)).change (z+2) (w+2)).change z w)
      (w+1) (z+1) (w+2) (z+2) (by omega) (by omega)]
    rw [allowedChange ((p.change (z+1) (w+1)).change (z+2) (w+2))
      z w (w+2) (z+2) (by omega) (by omega)]
    exact second

theorem primitiveBackAllowed (k : Operations.Kind) (z w : Nat)
    (room : 2*z+66 ≤ w) :
    ((((Primitive.formal k z).change (z+1) (w+1)).change (z+2) (w+2)).change
      z w).allowed (w+1) (z+1) = true ∧
    (((((Primitive.formal k z).change (z+1) (w+1)).change (z+2) (w+2)).change z w).change
      (w+1) (z+1)).allowed (w+2) (z+2) = true :=
  restoreAllowed (Primitive.formal k z) z w
    (Nat.le_trans (PrimitiveBounds.formalBound k z) room) (by omega)

#print axioms commute
#print axioms restore
#print axioms primitive
#print axioms primitiveOfRoom
#print axioms primitiveAllowed
#print axioms allowedChange
#print axioms restoreAllowed
#print axioms primitiveBackAllowed
end LTF.EXPORT.Shared.CopyRollback
