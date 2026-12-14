import LTF.EXPORT.SharedPrimitive
import LTF.B.FromTape.OperationGraphIndex

/-! Formal arithmetic graph naming certificates. Only the actual three
free argument images enter the scoped graph comparison; the copied
output retains the original graph's allocator and its free-for proof. -/
namespace LTF.EXPORT.Shared.Primitive
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

private theorem impIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (imp p r) = indices τ (imp q s) := by
  change imp (indices σ p) (indices σ r) = imp (indices τ q) (indices τ s)
  rw [first,second]

private theorem conjIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (conj p r) = indices τ (conj q s) :=
  congrArg neg (impIndices first (congrArg neg second))

private theorem allIndices {σ τ : Nat → Nat} {i j : Nat} {p q : Formula}
    (same : indices (atBinder i σ) p = indices (atBinder j τ) q) :
    indices σ (all i p) = indices τ (all j q) := congrArg (all 0) same

private theorem exIndices {σ τ : Nat → Nat} {i j : Nat} {p q : Formula}
    (same : indices (atBinder i σ) p = indices (atBinder j τ) q) :
    indices σ (ex i p) = indices τ (ex j q) :=
  congrArg (fun p : Formula => neg (all 0 (neg p))) same

theorem operationIndices (k : Operations.Kind) {m n : Nat}
    (x y z : Fin m) (x' y' z' : Fin n) (σ τ : Nat → Nat)
    (hx : σ x.val = τ x'.val) (hy : σ y.val = τ y'.val) (hz : σ z.val = τ z'.val) :
    indices σ (fromB ((Operations.operation k) x y z).body) =
      indices τ (fromB ((Operations.operation k) x' y' z').body) := by
  cases k with
  | plus => exact LTF.B.FromTape.OperationIndex.addition x y z x' y' z' σ τ hx hy hz
  | times => exact LTF.B.FromTape.OperationIndex.multiplication x y z x' y' z' σ τ hx hy hz
  | power => exact LTF.B.FromTape.OperationIndex.exponentiation x y z x' y' z' σ τ hx hy hz

theorem targetIndices (k : Operations.Kind) (z : Nat) (σ τ : Nat → Nat)
    (hx : σ 0 = τ (z+1)) (hy : σ 1 = τ (z+2)) (hz : σ 2 = τ z) :
    indices σ (Operations.target k) = indices τ (formal k z) := by
  cases k with
  | plus =>
    exact LTF.B.FromTape.OperationIndex.addition (0 : Fin 3) 1 2
      (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ σ τ hx hy hz
  | times =>
    exact LTF.B.FromTape.OperationIndex.multiplication (0 : Fin 3) 1 2
      (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ σ τ hx hy hz
  | power =>
    exact LTF.B.FromTape.OperationIndex.exponentiation (0 : Fin 3) 1 2
      (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ σ τ hx hy hz

theorem naturalNamesClosed (k : Operations.Kind) (z : Nat) : naturalNames k z := by
  have zx : z ≠ z+1 := by omega
  have zy : z ≠ z+2 := by omega
  have xy : z+1 ≠ z+2 := by omega
  unfold naturalNames Operations.close3
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · exact operationIndices k (0 : Fin 4) 1 2
      (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ _ _
      (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
      (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
      (by simp [atBinder])
  · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 2 z _ _
      (by simp [atBinder])

theorem totalNamesClosed (k : Operations.Kind) (z : Nat) : totalNames k z := by
  have zx : z ≠ z+1 := by omega
  have zy : z ≠ z+2 := by omega
  have xy : z+1 ≠ z+2 := by omega
  unfold totalNames Operations.close3
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · apply conjIndices
    · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 0 (z+1) _ _
        (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
    · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 1 (z+2) _ _
        (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
  · apply exIndices
    apply conjIndices
    · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 2 z _ _
        (by simp [atBinder])
    · exact operationIndices k (0 : Fin 4) 1 2
        (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ _ _
        (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
        (by simp [atBinder,zx,zy,xy,Ne.symm zx,Ne.symm zy,Ne.symm xy])
        (by simp [atBinder])

theorem uniqueNamesOfSafe (k : Operations.Kind) (z w : Nat)
    (high : z+2 < w) (safe : (formal k z).allowed z w = true) :
    uniqueNames k z w := by
  have zx : z ≠ z+1 := by omega
  have zy : z ≠ z+2 := by omega
  have xy : z+1 ≠ z+2 := by omega
  have zw : z ≠ w := by omega
  have xw : z+1 ≠ w := by omega
  have yw : z+2 ≠ w := by omega
  unfold uniqueNames close4
  apply allIndices
  apply allIndices
  apply allIndices
  apply allIndices
  apply impIndices
  · exact operationIndices k (0 : Fin 4) 1 2
      (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ _ _
      (by simp [atBinder,zx,zy,xy,zw,xw,yw,Ne.symm zx,Ne.symm zy,Ne.symm xy])
      (by simp [atBinder,zx,zy,xy,zw,xw,yw,Ne.symm zx,Ne.symm zy,Ne.symm xy])
      (by simp [atBinder,zw])
  · apply impIndices
    · rw [LTF.B.FromTape.Body.Witness.Index.changeSafe (formal k z) z w _ safe]
      exact operationIndices k (0 : Fin 4) 1 3
        (⟨z+1,by omega⟩ : Fin (z+3)) ⟨z+2,by omega⟩ ⟨z,by omega⟩ _ _
        (by simp [LTF.B.Fm.setAt,atBinder,zx,zy,xy,zw,xw,yw,
          Ne.symm zx,Ne.symm zy,Ne.symm xy])
        (by simp [LTF.B.Fm.setAt,atBinder,zx,zy,xy,zw,xw,yw,
          Ne.symm zx,Ne.symm zy,Ne.symm xy])
        (by simp [LTF.B.Fm.setAt,atBinder] <;> rfl)
    · change eq _ _ = eq _ _
      simp [atBinder,zw]

/-- The unchanged Boolean checker is certified from its actual fields. -/
theorem checkOfNames {k : Operations.Kind} {z w : Nat} (names : Names k z w) :
    check k z w = true := by
  unfold check
  exact decide_eq_true ⟨names.comparison,names.natural,names.total,names.unique⟩

#print axioms operationIndices
#print axioms targetIndices
#print axioms naturalNamesClosed
#print axioms totalNamesClosed
#print axioms uniqueNamesOfSafe
#print axioms checkOfNames
end LTF.EXPORT.Shared.Primitive
