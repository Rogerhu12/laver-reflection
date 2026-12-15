import LTF.EXPORT.SharedValueIndices
import LTF.EXPORT.SharedQuantifiers
import LTF.EXPORT.SharedIndexRename

/-! The bound-variable readiness certificate is structural. A common
scoped value graph compares two output names, and the existing index
support theorem supplies the free-occurrence certificate. -/
namespace LTF.EXPORT.Shared.BoundIndices
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)
open LTF.B.FromTape.Body.Witness.Index

private theorem topMonotone {n : Nat} (t : Term n) {a b : Nat} (ab : a ≤ b) :
    ValueIndices.freshTop a t ≤ ValueIndices.freshTop b t := by
  induction t generalizing a b with
  | var i => exact ab
  | num k => exact ab
  | add t u ih jh | mul t u ih jh | pow t u ih jh =>
    have left := ih (a := a+1) (b := b+1) (by omega)
    have right := jh (a := a+2) (b := b+2) (by omega)
    change max (ValueIndices.freshTop (a+1) t) (ValueIndices.freshTop (a+2) u) ≤
      max (ValueIndices.freshTop (b+1) t) (ValueIndices.freshTop (b+2) u)
    omega

private theorem nameAway (r d i z : Nat) (low : d ≤ z) (room : z < r) :
    ValueIndices.nameAt r d i ≠ z := by
  unfold ValueIndices.nameAt
  by_cases old : i < d
  · rw [if_pos old]
    omega
  · rw [if_neg old]
    omega

/-- Closing the output of the same term at either fresh name gives
the same index form. All old variables keep the same set names. -/
theorem valueUnder {n : Nat} (r d : Nat) (t : Term n) (z w : Nat)
    (lowZ : d ≤ z) (lowW : d ≤ w)
    (roomZ : ValueIndices.freshTop z t < r)
    (roomW : ValueIndices.freshTop w t < r) :
    indices (atBinder z id) (formalValue r d t z) =
      indices (atBinder w id) (formalValue r d t w) := by
  let ρ : Fin n → Fin (n+1) := fun i => i.castSucc
  let σ : Nat → Nat := fun i => if i < n then ValueIndices.nameAt r d i + 1 else 0
  have zBound : z < r :=
    Nat.lt_of_le_of_lt (ValueIndices.start_le z t) roomZ
  have wBound : w < r :=
    Nat.lt_of_le_of_lt (ValueIndices.start_le w t) roomW
  have envZ : ∀ i, σ (ρ i).val = atBinder z id (ValueIndices.nameAt r d i.val) := by
    intro i
    have away := nameAway r d i.val z lowZ zBound
    simp [σ,ρ,atBinder,i.isLt,away]
  have envW : ∀ i, σ (ρ i).val = atBinder w id (ValueIndices.nameAt r d i.val) := by
    intro i
    have away := nameAway r d i.val w lowW wBound
    simp [σ,ρ,atBinder,i.isLt,away]
  have outZ : σ (Fin.last n).val = atBinder z id z := by
    simp [σ,atBinder]
  have outW : σ (Fin.last n).val = atBinder w id w := by
    simp [σ,atBinder]
  have left := ValueIndices.valueIndices r d z t ρ (Fin.last n) σ (atBinder z id)
    envZ outZ lowZ roomZ
  have right := ValueIndices.valueIndices r d w t ρ (Fin.last n) σ (atBinder w id)
    envW outW lowW roomW
  exact left.symm.trans right

private theorem lowerRoom {n : Nat} (r d : Nat) (t : Term n)
    (room : ValueIndices.freshTop (d+2) t < r) :
    ValueIndices.freshTop (d+1) t < r :=
  Nat.lt_of_le_of_lt (topMonotone t (by omega)) room

/-- The spare name between the context and the chosen output is not
free in the value graph. No graph template is unfolded here. -/
theorem outside {n : Nat} (r d : Nat) (t : Term n)
    (room : ValueIndices.freshTop (d+2) t < r) :
    (formalValue r d t (d+2)).occurs (d+1) = false := by
  have same := valueUnder r d t (d+2) (d+1) (by omega) (by omega)
    room (lowerRoom r d t room)
  have fresh := LTF.B.FromTape.Body.Witness.Index.absent same
  have different : d+1 ≠ d+2 := by omega
  simpa [Formula.occurs,different] using fresh

/-- The old bound test and the normalized bound test differ only in
the name chosen for their existentially bound term output. -/
theorem same {n : Nat} (r d : Nat) (t : Term n)
    (room : ValueIndices.freshTop (d+2) t < r) :
    SchemeBody.Index.indices id
      (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
    SchemeBody.Index.indices id
      (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) := by
  have value := valueUnder r d t (d+2) (d+1) (by omega) (by omega)
    room (lowerRoom r d t room)
  have leftDifferent : d ≠ d+2 := by omega
  have rightDifferent : d ≠ d+1 := by omega
  have member :
      indices (atBinder (d+2) id) (mem d (d+2)) =
        indices (atBinder (d+1) id) (mem d (d+1)) := by
    simp [indices,atBinder,leftDifferent,rightDifferent]
  have result :
      indices id (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
        indices id (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) := by
    change neg (all 0 (neg
      (conj (indices (atBinder (d+2) id) (formalValue r d t (d+2)))
        (indices (atBinder (d+2) id) (mem d (d+2)))))) =
      neg (all 0 (neg
        (conj (indices (atBinder (d+1) id) (formalValue r d t (d+1)))
          (indices (atBinder (d+1) id) (mem d (d+1))))))
    rw [value,member]
  exact (SchemeBody.Index.commonIndices id _).trans
    (result.trans (SchemeBody.Index.commonIndices id _).symm)

#print axioms valueUnder
#print axioms outside
#print axioms same
end LTF.EXPORT.Shared.BoundIndices
