import LTF.B.FromTape.WitnessIndex
import LTF.B.FromTape.OperationSyntax

/-! The actual B numeral and successor templates have the same index
form whenever their free arguments have the same indices. Freshness
is proved for the names chosen by B itself, including argument 7 and
numerals whose output name is greater than 1. -/
namespace LTF.B.FromTape.Body.Witness.Index
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private def emptyName (x : Nat) := if x = 7 then 8 else 7

private theorem emptyNameFresh (x : Nat) : x ≠ emptyName x := by
  unfold emptyName
  by_cases same : x = 7
  · simp only [if_pos same]
    omega
  · simpa only [if_neg same] using same

private def successorName (x y : Nat) :=
  if x = 7 ∨ y = 7 then x+y+8 else 7

private theorem successorNameFresh (x y : Nat) :
    x ≠ successorName x y ∧ y ≠ successorName x y := by
  unfold successorName
  by_cases same : x = 7 ∨ y = 7
  · simp only [if_pos same]
    constructor <;> omega
  · simp only [if_neg same]
    exact ⟨fun h => same (.inl h),fun h => same (.inr h)⟩

private theorem alternateFresh (x : Nat) : x ≠ 1-x := by
  omega

private theorem emptyAtNormal (x : Nat) (σ : Nat → Nat) :
    indices σ (fromB (LTF.B.emptyAt x)) =
      all 0 (neg (mem 0 (σ x+1))) := by
  change all 0 (neg (mem
    (atBinder (emptyName x) σ (emptyName x))
    (atBinder (emptyName x) σ x))) = _
  simp only [atBinder,if_pos rfl,if_neg (emptyNameFresh x)]

private def successorForm (x y : Nat) : Formula :=
  all 0 (iff (mem 0 (y+1)) (imp (neg (mem 0 (x+1))) (eq 0 (x+1))))

private theorem succAtNormal (x y : Nat) (σ : Nat → Nat) :
    indices σ (fromB (LTF.B.succAt x y)) = successorForm (σ x) (σ y) := by
  obtain ⟨freshX,freshY⟩ := successorNameFresh x y
  change all 0
    (iff (mem (atBinder (successorName x y) σ (successorName x y))
        (atBinder (successorName x y) σ y))
      (imp (neg (mem (atBinder (successorName x y) σ (successorName x y))
          (atBinder (successorName x y) σ x)))
        (eq (atBinder (successorName x y) σ (successorName x y))
          (atBinder (successorName x y) σ x)))) = _
  simp only [successorForm,atBinder,if_pos rfl,if_neg freshX,if_neg freshY]

theorem emptyAtIndices (x y : Nat) (σ τ : Nat → Nat)
    (same : σ x = τ y) :
    indices σ (fromB (LTF.B.emptyAt x)) =
      indices τ (fromB (LTF.B.emptyAt y)) := by
  rw [emptyAtNormal,emptyAtNormal,same]

/-- B's successor chooses a fresh binder even when an argument is 7.
No distinctness between the two free arguments is required. -/
theorem succAtIndices (x y u v : Nat) (σ τ : Nat → Nat)
    (first : σ x = τ u) (second : σ y = τ v) :
    indices σ (fromB (LTF.B.succAt x y)) =
      indices τ (fromB (LTF.B.succAt u v)) := by
  rw [succAtNormal,succAtNormal,first,second]

/-- Every numeral is compared in its original compact `pack` syntax.
The induction binds B's actual name `1-x`, whose freshness holds for
every natural-number name x. -/
theorem nmIndices (k x y : Nat) (σ τ : Nat → Nat)
    (same : σ x = τ y) :
    indices σ (fromB (LTF.B.nm k x)) =
      indices τ (fromB (LTF.B.nm k y)) := by
  induction k generalizing x y σ τ with
  | zero => exact emptyAtIndices x y σ τ same
  | succ k ih =>
    change neg (all 0
      (imp (indices (atBinder (1-x) σ) (fromB (LTF.B.nm k (1-x))))
        (neg (indices (atBinder (1-x) σ) (fromB (LTF.B.succAt (1-x) x)))))) =
      neg (all 0
        (imp (indices (atBinder (1-y) τ) (fromB (LTF.B.nm k (1-y))))
          (neg (indices (atBinder (1-y) τ) (fromB (LTF.B.succAt (1-y) y))))))
    have child := ih (1-x) (1-y) (atBinder (1-x) σ) (atBinder (1-y) τ)
      (by simp only [atBinder,if_pos rfl])
    have step := succAtIndices (1-x) x (1-y) y
      (atBinder (1-x) σ) (atBinder (1-y) τ)
      (by simp only [atBinder,if_pos rfl])
      (by simp only [atBinder,if_neg (alternateFresh x),if_neg (alternateFresh y),same])
    rw [child,step]

theorem numeralIndices (k x y : Nat) (σ τ : Nat → Nat)
    (same : σ x = τ y) :
    indices σ (OperationSyntax.numeral k x) =
      indices τ (OperationSyntax.numeral k y) :=
  nmIndices k x y σ τ same

theorem zeroIndices (x y : Nat) (σ τ : Nat → Nat)
    (same : σ x = τ y) :
    indices σ (OperationSyntax.numeral 0 x) =
      indices τ (OperationSyntax.numeral 0 y) :=
  numeralIndices 0 x y σ τ same

theorem oneIndices (x y : Nat) (σ τ : Nat → Nat)
    (same : σ x = τ y) :
    indices σ (OperationSyntax.numeral 1 x) =
      indices τ (OperationSyntax.numeral 1 y) :=
  numeralIndices 1 x y σ τ same

theorem successorIndices (x y u v : Nat) (σ τ : Nat → Nat)
    (first : σ x = τ u) (second : σ y = τ v) :
    indices σ (OperationSyntax.successor x y) =
      indices τ (OperationSyntax.successor u v) :=
  succAtIndices x y u v σ τ first second

#print axioms emptyAtIndices
#print axioms succAtIndices
#print axioms nmIndices
#print axioms numeralIndices
#print axioms successorIndices
end LTF.B.FromTape.Body.Witness.Index
