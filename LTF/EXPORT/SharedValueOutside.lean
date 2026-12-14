import LTF.EXPORT.SharedValueIndices

/-! Free-occurrence certificates for the formal value graph. The
comparison keeps the original output allocator, even when the queried
name is above the shared parameter. -/
namespace LTF.EXPORT.Shared.ValueOutside
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term)
open LTF.B.FromTape.Body.Witness.Index

private theorem nameAway (r d i v : Nat) (low : d ≤ v) (different : v ≠ r) :
    ValueIndices.nameAt r d i ≠ v := by
  unfold ValueIndices.nameAt
  by_cases old : i < d
  · rw [if_pos old]
    omega
  · rw [if_neg old]
    exact Ne.symm different

/-- Only the original output needs allocator room. The queried name
may be arbitrarily large, provided it is neither an input nor the output. -/
theorem outside {n : Nat} (r d : Nat) (t : Term n) (z v : Nat)
    (low : d ≤ z) (room : ValueIndices.freshTop z t < r)
    (above : d ≤ v) (parameter : v ≠ r) (output : v ≠ z) :
    (formalValue r d t z).occurs v = false := by
  let a := r+z+v+d+1
  have da : d ≤ a := by dsimp [a]; omega
  have ar : a ≠ r := by dsimp [a]; omega
  have za : z ≠ a := by dsimp [a]; omega
  have va : v ≠ a := by dsimp [a]; omega
  let ρ : Fin n → Fin (n+1) := fun i => i.castSucc
  let σ : Nat → Nat := fun i =>
    if i < n then ValueIndices.nameAt r d i + 1 else z+1
  have inputsA : ∀ i, σ (ρ i).val = atBinder a id (ValueIndices.nameAt r d i.val) := by
    intro i
    have away := nameAway r d i.val a da ar
    simp [σ,ρ,atBinder,i.isLt,away]
  have inputsV : ∀ i, σ (ρ i).val = atBinder v id (ValueIndices.nameAt r d i.val) := by
    intro i
    have away := nameAway r d i.val v above parameter
    simp [σ,ρ,atBinder,i.isLt,away]
  have outA : σ (Fin.last n).val = atBinder a id z := by
    simp [σ,atBinder,za]
  have outV : σ (Fin.last n).val = atBinder v id z := by
    simp [σ,atBinder,Ne.symm output]
  have left := ValueIndices.valueIndices r d z t ρ (Fin.last n) σ (atBinder a id)
    inputsA outA low room
  have right := ValueIndices.valueIndices r d z t ρ (Fin.last n) σ (atBinder v id)
    inputsV outV low room
  have fresh := LTF.B.FromTape.Body.Witness.Index.absent (left.symm.trans right)
  simpa [Formula.occurs,va] using fresh

/-- Ordinary substitution can introduce only its destination name. -/
theorem changeOutside (p : Formula) (i j v : Nat)
    (fresh : p.occurs v = false) (different : v ≠ j) :
    (p.change i j).occurs v = false := by
  induction p with
  | eq x y | mem x y =>
    have vx : v ≠ x := by
      intro same
      subst v
      simp [Formula.occurs] at fresh
    have vy : v ≠ y := by
      intro same
      subst v
      simp [Formula.occurs] at fresh
    by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [Formula.change,Formula.occurs,hx,hy,vx,vy,different]
  | neg p ih => exact ih fresh
  | imp p q ih jh =>
    have fp : p.occurs v = false := by
      cases h : p.occurs v with
      | false => exact h
      | true => simp [Formula.occurs,h] at fresh
    have fq : q.occurs v = false := by
      cases h : q.occurs v with
      | false => exact h
      | true => simp [Formula.occurs,h] at fresh
    simp [Formula.change,Formula.occurs,ih fp,jh fq]
  | all x p ih =>
    by_cases same : v = x
    · simp [Formula.change,Formula.occurs,same]
    · have fp : p.occurs v = false := by
        simpa [Formula.occurs,same] using fresh
      by_cases stop : x = i
      · simp [Formula.change,stop,Formula.occurs,same,fp]
      · simp [Formula.change,stop,Formula.occurs,same,ih fp]

#print axioms outside
#print axioms changeOutside
end LTF.EXPORT.Shared.ValueOutside
