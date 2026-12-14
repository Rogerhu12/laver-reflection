import LTF.EXPORT.SharedVariable

/-! Variable naming certificates follow from three distinct names.
The natural-number formulas are compared by their free-name indices;
the original finite checker is then discharged from its three fields. -/
namespace LTF.EXPORT.Shared.Variable
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

private theorem eqIndices {σ τ : Nat → Nat} {a b c d : Nat}
    (first : σ a = τ c) (second : σ b = τ d) :
    indices σ (eq a b) = indices τ (eq c d) := by
  change eq (σ a) (σ b) = eq (τ c) (τ d)
  rw [first,second]

private theorem negIndices {σ τ : Nat → Nat} {p q : Formula}
    (same : indices σ p = indices τ q) :
    indices σ (neg p) = indices τ (neg q) := congrArg neg same

private theorem impIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (imp p r) = indices τ (imp q s) := by
  change imp (indices σ p) (indices σ r) = imp (indices τ q) (indices τ s)
  rw [first,second]

private theorem conjIndices {σ τ : Nat → Nat} {p q r s : Formula}
    (first : indices σ p = indices τ q) (second : indices σ r = indices τ s) :
    indices σ (conj p r) = indices τ (conj q s) :=
  negIndices (impIndices first (negIndices second))

private theorem allIndices {σ τ : Nat → Nat} {i j : Nat} {p q : Formula}
    (same : indices (atBinder i σ) p = indices (atBinder j τ) q) :
    indices σ (all i p) = indices τ (all j q) := congrArg (all 0) same

private theorem exIndices {σ τ : Nat → Nat} {i j : Nat} {p q : Formula}
    (same : indices (atBinder i σ) p = indices (atBinder j τ) q) :
    indices σ (ex i p) = indices τ (ex j q) :=
  negIndices (allIndices (negIndices same))

/-- Each original closed comparison follows from distinct variable names. -/
theorem namesOfDistinct (a z w : Nat)
    (az : a ≠ z) (aw : a ≠ w) (zw : z ≠ w) : Names a z w := by
  constructor
  · unfold close2
    apply allIndices
    apply allIndices
    apply impIndices
    · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 0 a _ _
        (by simp [atBinder,az])
    · apply impIndices
      · apply eqIndices <;> simp [atBinder,az]
      · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 1 z _ _
          (by simp [atBinder])
  · apply allIndices
    apply impIndices
    · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 0 a _ _
        (by simp [atBinder])
    · apply exIndices
      apply conjIndices
      · exact LTF.B.FromTape.Body.Witness.Index.naturalIndices 1 z _ _
          (by simp [atBinder])
      · apply eqIndices <;> simp [atBinder,az]
  · simp [Operations.close3,indices,conj,Formula.change,atBinder,az,aw,zw]

/-- Preserve the original checker and supply exactly the conjunction it decides. -/
theorem checkOfNames {a z w : Nat} (names : Names a z w) : check a z w = true := by
  unfold check
  exact decide_eq_true ⟨names.natural,names.total,names.unique⟩

theorem checkOfDistinct (a z w : Nat)
    (az : a ≠ z) (aw : a ≠ w) (zw : z ≠ w) : check a z w = true :=
  checkOfNames (namesOfDistinct a z w az aw zw)

#print axioms namesOfDistinct
#print axioms checkOfNames
#print axioms checkOfDistinct
end LTF.EXPORT.Shared.Variable
