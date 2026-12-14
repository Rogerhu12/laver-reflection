import LTF.B.FromTape.IterateSeed
import LTF.B.FromTape.IndexRename
import LTF.B.FromTape.OperationFreshIndex

/-! Compare the two existential step packages while leaving their
recursion formula abstract. The four differing free-name images are
excluded by the existing Ready certificate. -/
namespace LTF.B.FromTape.Iterate.PackedIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (atBinder)
open LTF.B.FromTape.OperationFreshIndex (andAt arrowAt allAt exAt)

private theorem unchangedOccurs {p : Formula} {v x y : Nat}
    (hx : v ≠ x) (hy : v ≠ y) :
    (p.change x y).occurs v = p.occurs v := by
  have bx : (v == x) = false := by
    cases h : (v == x) with
    | false => rfl
    | true => exact False.elim (hx (beq_iff_eq.mp h))
  have byy : (v == y) = false := by
    cases h : (v == y) with
    | false => rfl
    | true => exact False.elim (hy (beq_iff_eq.mp h))
  induction p with
  | eq a b =>
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [Formula.change,Formula.occurs,ha,hb,bx,byy]
  | mem a b =>
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp [Formula.change,Formula.occurs,ha,hb,bx,byy]
  | neg p ih => exact ih
  | imp p q ih jh => simp only [Formula.change,Formula.occurs,ih,jh]
  | all a p ih =>
    by_cases ha : a = x
    · simp only [Formula.change,if_pos ha]
    · simp only [Formula.change,if_neg ha,Formula.occurs,ih]

private theorem sampleMissing {p : Formula} {v : Nat}
    (hv8 : v ≠ 8) (hv17 : v ≠ 17)
    (hv18 : v ≠ 18) (hv19 : v ≠ 19)
    (h : (samples p).occurs v = false) : p.occurs v = false := by
  cases hp : p.occurs v with
  | false => rfl
  | true =>
    have whole : (samples p).occurs v = true := by
      simp [samples,witnesses,row,ex,conj,Formula.occurs,
        hv8,hv17,hv18,hv19,hp]
    have bad : false = true := h.symm.trans whole
    cases bad

private theorem missingNe {p : Formula} {v w : Nat}
    (missing : p.occurs w = false) (present : p.occurs v = true) : v ≠ w := by
  intro same
  subst v
  have bad : false = true := missing.symm.trans present
  cases bad

private def packedEnv : Nat → Nat :=
  atBinder 11 (atBinder 10 (atBinder 9 (atBinder 8 id)))

private def sampleEnv : Nat → Nat :=
  atBinder 19 (atBinder 18 (atBinder 17 (atBinder 8 id)))

private def rightEnv : Nat → Nat :=
  B.Fm.setAt packedEnv 19 (packedEnv 11)

private def targetEnv : Nat → Nat :=
  B.Fm.setAt rightEnv 18 (rightEnv 10)

private theorem namesAgree (v : Nat)
    (h9 : v ≠ 9) (h10 : v ≠ 10) (h11 : v ≠ 11) (h17 : v ≠ 17) :
    targetEnv v = sampleEnv v := by
  by_cases h18 : v = 18
  · subst v
    rfl
  by_cases h19 : v = 19
  · subst v
    rfl
  simp [targetEnv,rightEnv,packedEnv,sampleEnv,B.Fm.setAt,atBinder,
    h9,h10,h11,h17,h18,h19]

private theorem tailNames {p : Formula} (h : Ready p) :
    Body.Witness.Index.indices packedEnv (target p) =
      Body.Witness.Index.indices sampleEnv p := by
  have no9 : p.occurs 9 = false :=
    sampleMissing (by decide) (by decide) (by decide) (by decide) h.newJ
  have no10 : p.occurs 10 = false :=
    sampleMissing (by decide) (by decide) (by decide) (by decide) h.newA
  have no11 : p.occurs 11 = false :=
    sampleMissing (by decide) (by decide) (by decide) (by decide) h.newB
  have no17 : p.occurs 17 = false := by
    have a := unchangedOccurs (p := p.change 18 10) (v := 17)
      (x := 19) (y := 11) (by decide) (by decide)
    have b := unchangedOccurs (p := p) (v := 17)
      (x := 18) (y := 10) (by decide) (by decide)
    exact (a.trans b).symm.trans h.oldJ
  have same : Body.Witness.Index.indices targetEnv p =
      Body.Witness.Index.indices sampleEnv p := by
    apply Body.Witness.Index.congrFree
    intro v hv
    exact namesAgree v (missingNe no9 hv) (missingNe no10 hv)
      (missingNe no11 hv) (missingNe no17 hv)
  have second := Body.Witness.Index.changeSafe
    (p.change 18 10) 19 11 packedEnv h.right
  have first := Body.Witness.Index.changeSafe p 18 10 rightEnv h.left
  exact second.trans (first.trans same)

private theorem successorNames :
    Body.Witness.Index.indices packedEnv (Formula.succAt 8 9) =
      Body.Witness.Index.indices sampleEnv (Formula.succAt 8 17) := by
  rfl

private theorem previousNames :
    Body.Witness.Index.indices packedEnv (query 8 10) =
      Body.Witness.Index.indices sampleEnv (query 8 18) := by
  change Body.Witness.Index.indices packedEnv (LTF.UD1.GraphForm.entry 12 2 8 10) =
    Body.Witness.Index.indices sampleEnv (LTF.UD1.GraphForm.entry 12 2 8 18)
  exact OperationFreshIndex.entry 12 12 2 8 10 2 8 18 packedEnv sampleEnv
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.above (by decide)) rfl rfl rfl

private theorem followingNames :
    Body.Witness.Index.indices packedEnv (query 9 11) =
      Body.Witness.Index.indices sampleEnv (query 17 19) := by
  change Body.Witness.Index.indices packedEnv (LTF.UD1.GraphForm.entry 12 2 9 11) =
    Body.Witness.Index.indices sampleEnv (LTF.UD1.GraphForm.entry 12 2 17 19)
  exact OperationFreshIndex.entry 12 12 2 9 11 2 17 19 packedEnv sampleEnv
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide))
    (OperationFreshIndex.below (by decide)) (OperationFreshIndex.above (by decide))
    (OperationFreshIndex.above (by decide)) rfl rfl rfl

/-- Restore the original existential names using only the step's
existing substitution and freshness certificates. -/
theorem aligned {p : Formula} (h : Ready p) :
    Body.Witness.Index.indices id (Seed.packed (target p)) =
      Body.Witness.Index.indices id (samples p) := by
  let σ₁ := atBinder 8 id
  let σ₂ := atBinder 9 σ₁
  let τ₂ := atBinder 17 σ₁
  let σ₃ := atBinder 10 σ₂
  let τ₃ := atBinder 18 τ₂
  unfold Seed.packed samples witnesses row
  apply allAt id id
  apply arrowAt σ₁ σ₁
  · rfl
  · apply exAt σ₁ σ₁
    apply exAt σ₂ τ₂
    apply exAt σ₃ τ₃
    apply andAt packedEnv sampleEnv
    · exact successorNames
    · apply andAt packedEnv sampleEnv
      · exact previousNames
      · exact andAt packedEnv sampleEnv followingNames (tailNames h)

#print axioms aligned
end LTF.B.FromTape.Iterate.PackedIndex
