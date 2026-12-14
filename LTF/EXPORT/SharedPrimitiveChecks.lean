import LTF.EXPORT.SharedPrimitiveNames
import LTF.EXPORT.SharedPrimitiveRawIndex

/-! Assemble all four original primitive naming fields from the
separate raw and scoped graph comparisons. The Boolean checker itself
is unchanged. -/
namespace LTF.EXPORT.Shared.Primitive
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices)

private theorem arrowAt {σ τ : Nat → Nat} {p q p' q' : Formula}
    (hp : indices σ p = indices τ p') (hq : indices σ q = indices τ q') :
    indices σ (imp p q) = indices τ (imp p' q') := by
  change imp (indices σ p) (indices σ q) = imp (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem andAt {σ τ : Nat → Nat} {p q p' q' : Formula}
    (hp : indices σ p = indices τ p') (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') :=
  congrArg neg (arrowAt hp (congrArg neg hq))

theorem comparisonNamesClosed (k : Operations.Kind) (z : Nat) :
    comparisonNames k z := by
  have formal := targetIndices k z RawIndex.sourceEnv (RawIndex.targetEnv z)
    (RawIndex.firstImage z) (RawIndex.secondImage z) (RawIndex.thirdImage z)
  have raw := RawIndex.comparison k z
  have body := arrowAt (RawIndex.guard z)
    (andAt (arrowAt formal raw) (arrowAt raw formal))
  exact congrArg (fun p : Formula => all 0 (all 0 (all 0 p))) body

theorem namesOfSafe (k : Operations.Kind) (z w : Nat)
    (high : z+2 < w) (safe : (formal k z).allowed z w = true) : Names k z w :=
  ⟨comparisonNamesClosed k z,naturalNamesClosed k z,totalNamesClosed k z,
    uniqueNamesOfSafe k z w high safe⟩

theorem checkOfSafe (k : Operations.Kind) (z w : Nat)
    (high : z+2 < w) (safe : (formal k z).allowed z w = true) : check k z w = true :=
  checkOfNames (namesOfSafe k z w high safe)

/-- A bound on all names supplies the actual ordinary-substitution
certificate. It is not inferred from the graph's free support. -/
theorem namesOfBound (k : Operations.Kind) (z w : Nat)
    (high : z+2 < w) (bound : (formal k z).bound ≤ w) : Names k z w :=
  namesOfSafe k z w high (SchemeBody.Index.reversible (formal k z) z w bound).1

theorem checkOfBound (k : Operations.Kind) (z w : Nat)
    (high : z+2 < w) (bound : (formal k z).bound ≤ w) : check k z w = true :=
  checkOfNames (namesOfBound k z w high bound)

#print axioms comparisonNamesClosed
#print axioms namesOfSafe
#print axioms checkOfSafe
#print axioms namesOfBound
#print axioms checkOfBound
end LTF.EXPORT.Shared.Primitive
