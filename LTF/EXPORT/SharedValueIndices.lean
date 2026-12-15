import LTF.EXPORT.SharedTermSyntax
import LTF.B.FromTape.OperationGraphIndex

/-! Structural comparison of the old scoped term compiler with the
independent writer's allocator. The explicit room condition prevents
its two temporary binders from capturing the free parameter. -/
namespace LTF.EXPORT.Shared.ValueIndices
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)
open LTF.B.FromTape.Body.Witness.Index

def nameAt (r d i : Nat) := if i < d then d-1-i else r

/-- The largest output or temporary name allocated by this term.
Arithmetic graph binders stay local to their own operand formulas. -/
def freshTop {n : Nat} (z : Nat) (t : Term n) : Nat :=
  match t with
  | .var _ | .num _ => z
  | .add t u | .mul t u | .pow t u =>
    max (freshTop (z+1) t) (freshTop (z+2) u)
termination_by structural t

theorem start_le {n : Nat} (z : Nat) (t : Term n) : z ≤ freshTop z t := by
  induction t generalizing z with
  | var i => exact Nat.le_refl z
  | num k => exact Nat.le_refl z
  | add t u ih jh | mul t u ih jh | pow t u ih jh =>
    change z ≤ max (freshTop (z+1) t) (freshTop (z+2) u)
    exact Nat.le_trans (Nat.le_trans (Nat.le_succ z) (ih (z+1)))
      (Nat.le_max_left _ _)

theorem top_lift {n : Nat} (z : Nat) (t : Term n) :
    freshTop z t.lift = freshTop z t := by
  induction t generalizing z with
  | var i => rfl
  | num k => rfl
  | add t u ih jh | mul t u ih jh | pow t u ih jh =>
    simp only [Term.lift,freshTop,ih,jh]

theorem nameAt_lift (r d i : Nat) : nameAt r (d+1) (i+1) = nameAt r d i := by
  unfold nameAt
  by_cases old : i < d
  · have lifted : i+1 < d+1 := by omega
    rw [if_pos lifted,if_pos old]
    omega
  · have lifted : ¬ i+1 < d+1 := by omega
    rw [if_neg lifted,if_neg old]

private theorem formalTermLift {n : Nat} (r d : Nat) (t : Term n) (z : Nat) :
    formalTerm r (d+1) t.lift z = formalTerm r d t z := by
  induction t generalizing z with
  | var i =>
    change LTF.B.Fm.eq (nameAt r (d+1) (i.val+1)) z =
      LTF.B.Fm.eq (nameAt r d i.val) z
    rw [nameAt_lift]
  | num k => rfl
  | add t u ih jh | mul t u ih jh | pow t u ih jh =>
    simp only [Term.lift,formalTerm,ih,jh]

theorem formal_lift {n : Nat} (r d : Nat) (t : Term n) (z : Nat) :
    formalValue r (d+1) t.lift z = formalValue r d t z :=
  congrArg fromB (formalTermLift r d t z)

private theorem nameAway (r d i z : Nat) (low : d ≤ z) (room : z+2 < r) :
    nameAt r d i ≠ z+1 ∧ nameAt r d i ≠ z+2 := by
  unfold nameAt
  by_cases old : i < d
  · rw [if_pos old]
    constructor <;> omega
  · rw [if_neg old]
    constructor <;> omega

private theorem environmentUnder {n m : Nat} (r d z' : Nat)
    (ρ : Fin n → Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (nameAt r d i.val))
    (low : d ≤ z') (room : z'+2 < r) :
    ∀ i, LTF.B.FromTape.OperationIndex.under m σ 2 (ρ i).val =
      LTF.B.FromTape.OperationIndex.under (z'+1) τ 2 (nameAt r d i.val) := by
  intro i
  have src0 : (ρ i).val ≠ m := Nat.ne_of_lt (ρ i).isLt
  have src1 : (ρ i).val ≠ m+1 := by have h := (ρ i).isLt; omega
  obtain ⟨dst0,dst1⟩ := nameAway r d i.val z' low room
  change atBinder (m+1) (atBinder m σ) (ρ i).val =
    atBinder (z'+2) (atBinder (z'+1) τ) (nameAt r d i.val)
  simp only [atBinder,if_neg src0,if_neg src1,if_neg dst0,if_neg dst1]
  exact congrArg (fun a : Nat => a+1+1) (env i)

private theorem andAt (σ τ : Nat → Nat) {p q p' q' : Formula}
    (hp : indices σ p = indices τ p')
    (hq : indices σ q = indices τ q') :
    indices σ (conj p q) = indices τ (conj p' q') := by
  change conj (indices σ p) (indices σ q) =
    conj (indices τ p') (indices τ q')
  rw [hp,hq]

private theorem exAt (σ τ : Nat → Nat) {m n : Nat} {p q : Formula}
    (h : indices (atBinder m σ) p = indices (atBinder n τ) q) :
    indices σ (ex m p) = indices τ (ex n q) := by
  change neg (all 0 (neg (indices (atBinder m σ) p))) =
    neg (all 0 (neg (indices (atBinder n τ) q)))
  exact congrArg (fun a : Formula => neg (all 0 (neg a))) h

private def ValueProperty {n : Nat} (r d : Nat) (t : Term n) : Prop :=
  ∀ {m : Nat} (z' : Nat) (ρ : Fin n → Fin m) (z : Fin m) (σ τ : Nat → Nat),
    (∀ i, σ (ρ i).val = τ (nameAt r d i.val)) →
    σ z.val = τ z' → d ≤ z' → freshTop z' t < r →
    indices σ (fromB (LTF.B.ArithGraph.value t ρ z).body) =
      indices τ (formalValue r d t z')

private theorem binaryProperty {n : Nat} (r d : Nat) (t u : Term n)
    (op : LTF.B.ArithGraph.Ternary)
    (uniform : ∀ {a b : Nat} (x y z : Fin a) (x' y' z' : Fin b) (σ τ : Nat → Nat),
      σ x.val = τ x'.val → σ y.val = τ y'.val → σ z.val = τ z'.val →
      indices σ (fromB (op x y z).body) =
        indices τ (fromB (op x' y' z').body))
    (left : ValueProperty r d t) (right : ValueProperty r d u)
    {m : Nat} (z' : Nat) (ρ : Fin n → Fin m) (z : Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (nameAt r d i.val))
    (out : σ z.val = τ z') (low : d ≤ z')
    (room : max (freshTop (z'+1) t) (freshTop (z'+2) u) < r) :
    indices σ (fromB (LTF.B.ArithGraph.combine op z
      (LTF.B.ArithGraph.value t (LTF.B.ArithGraph.u₂ ∘ ρ) (Fin.last m).castSucc)
      (LTF.B.ArithGraph.value u (LTF.B.ArithGraph.u₂ ∘ ρ) (Fin.last (m+1)))).body) =
      indices τ (fromB (formalBinary op z'
        (formalTerm r d t (z'+1)) (formalTerm r d u (z'+2)))) := by
  let σ₂ := LTF.B.FromTape.OperationIndex.under m σ 2
  let τ₂ := LTF.B.FromTape.OperationIndex.under (z'+1) τ 2
  have roomLeft : freshTop (z'+1) t < r :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) room
  have roomRight : freshTop (z'+2) u < r :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) room
  have bound : z'+2 < r := Nat.lt_of_le_of_lt (start_le (z'+2) u) roomRight
  have inputs : ∀ i, σ₂ ((LTF.B.ArithGraph.u₂ ∘ ρ) i).val =
      τ₂ (nameAt r d i.val) :=
    environmentUnder r d z' ρ σ τ env low bound
  have first : σ₂ m = τ₂ (z'+1) :=
    LTF.B.FromTape.OperationIndex.liftFresh m (z'+1) σ τ 2 0 (by decide)
  have second : σ₂ (m+1) = τ₂ (z'+2) :=
    LTF.B.FromTape.OperationIndex.liftFresh m (z'+1) σ τ 2 1 (by decide)
  have output : σ₂ z.val = τ₂ z' :=
    LTF.B.FromTape.OperationIndex.liftOld z (Fin.last z') σ τ 2 out
  have childLeft := left (z'+1) (LTF.B.ArithGraph.u₂ ∘ ρ)
    (Fin.last m).castSucc σ₂ τ₂ inputs first (by omega) roomLeft
  have childRight := right (z'+2) (LTF.B.ArithGraph.u₂ ∘ ρ)
    (Fin.last (m+1)) σ₂ τ₂ inputs second (by omega) roomRight
  have operation := uniform (Fin.last m).castSucc (Fin.last (m+1)) z.castSucc.castSucc
    (⟨z'+1,by omega⟩ : Fin (z'+3)) ⟨z'+2,by omega⟩ ⟨z',by omega⟩
    σ₂ τ₂ first second output
  change indices σ (ex m (ex (m+1)
    (conj (fromB (LTF.B.ArithGraph.value t
      (LTF.B.ArithGraph.u₂ ∘ ρ) (Fin.last m).castSucc).body)
      (conj (fromB (LTF.B.ArithGraph.value u
        (LTF.B.ArithGraph.u₂ ∘ ρ) (Fin.last (m+1))).body)
        (fromB (op (Fin.last m).castSucc (Fin.last (m+1)) z.castSucc.castSucc).body))))) =
    indices τ (ex (z'+1) (ex (z'+2)
      (conj (formalValue r d t (z'+1))
        (conj (formalValue r d u (z'+2))
          (fromB (op (j := z'+3) ⟨z'+1,by omega⟩
            ⟨z'+2,by omega⟩ ⟨z',by omega⟩).body)))))
  apply exAt σ τ
  apply exAt (atBinder m σ) (atBinder (z'+1) τ)
  exact andAt σ₂ τ₂ childLeft (andAt σ₂ τ₂ childRight operation)

private theorem allValues {n : Nat} (r d : Nat) (t : Term n) :
    ValueProperty r d t := by
  induction t with
  | var i =>
    intro m z' ρ z σ τ env out low room
    change eq (σ (ρ i).val) (σ z.val) =
      eq (τ (nameAt r d i.val)) (τ z')
    rw [env i,out]
  | num k =>
    intro m z' ρ z σ τ env out low room
    exact nmIndices k z.val z' σ τ out
  | add t u ih jh =>
    exact binaryProperty r d t u LTF.B.ArithGraph.addition
      LTF.B.FromTape.OperationIndex.addition ih jh
  | mul t u ih jh =>
    exact binaryProperty r d t u LTF.B.ArithGraph.multiplication
      LTF.B.FromTape.OperationIndex.multiplication ih jh
  | pow t u ih jh =>
    exact binaryProperty r d t u LTF.B.ArithGraph.exponentiation
      LTF.B.FromTape.OperationIndex.exponentiation ih jh

/-- The original scoped value and the independent allocator have the
same bound-name indices. Both capture-prevention inequalities are kept. -/
theorem valueIndices {n m : Nat} (r d z' : Nat) (t : Term n)
    (ρ : Fin n → Fin m) (z : Fin m) (σ τ : Nat → Nat)
    (env : ∀ i, σ (ρ i).val = τ (nameAt r d i.val))
    (out : σ z.val = τ z') (low : d ≤ z') (room : freshTop z' t < r) :
    indices σ (fromB (LTF.B.ArithGraph.value t ρ z).body) =
      indices τ (formalValue r d t z') :=
  allValues r d t z' ρ z σ τ env out low room

#print axioms formal_lift
#print axioms valueIndices
end LTF.EXPORT.Shared.ValueIndices
