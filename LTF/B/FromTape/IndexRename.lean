import LTF.B.FromTape.WitnessIndex
import LTF.B.FromTape.OperationSyntax

/-! Bound-name indices commute with the actual capture-avoiding
renaming algorithm. Only the images of free names are relevant. -/
namespace LTF.B.FromTape.Body.Witness.Index
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private theorem impCongr {p q r s : Formula} (a : p = q) (b : r = s) :
    imp p r = imp q s := by
  cases a
  cases b
  rfl

theorem congrOnFree (p : LTF.B.Fm) (σ τ : Nat → Nat)
    (h : ∀ i, p.free i = true → σ i = τ i) :
    indices σ (fromB p) = indices τ (fromB p) := by
  induction p generalizing σ τ with
  | eq x y =>
    change eq (σ x) (σ y) = eq (τ x) (τ y)
    rw [h x (by simp [LTF.B.Fm.free]),h y (by simp [LTF.B.Fm.free])]
  | mem x y =>
    change mem (σ x) (σ y) = mem (τ x) (τ y)
    rw [h x (by simp [LTF.B.Fm.free]),h y (by simp [LTF.B.Fm.free])]
  | neg p ih =>
    exact congrArg Formula.neg (ih σ τ h)
  | imp p q ih jh =>
    apply impCongr
    · exact ih σ τ (fun i hi => h i (by simp only [LTF.B.Fm.free,hi,Bool.true_or]))
    · exact jh σ τ (fun i hi => h i (by simp only [LTF.B.Fm.free,hi,Bool.or_true]))
  | all z p ih =>
    change all 0 (indices (atBinder z σ) (fromB p)) =
      all 0 (indices (atBinder z τ) (fromB p))
    apply congrArg (all 0)
    apply ih
    intro i hi
    by_cases same : i = z
    · simp [atBinder,same]
    · have free : (LTF.B.Fm.all z p).free i = true := by
        simp [LTF.B.Fm.free,same,hi]
      simp [atBinder,same,h i free]

theorem congrFree (p : Formula) (σ τ : Nat → Nat)
    (h : ∀ i, p.occurs i = true → σ i = τ i) :
    indices σ p = indices τ p := by
  have a := congrOnFree (toB p) σ τ
    (fun i hi => h i ((occurs_toB i p).symm.trans hi))
  simpa only [OpenB.back] using a

/-- No injectivity assumption is required: binders are chosen by the
verified capture-avoiding substitution, and only free images matter. -/
theorem renameIndices (p : LTF.B.Fm) (ρ σ : Nat → Nat) :
    indices σ (fromB (p.rename ρ)) = indices (σ ∘ ρ) (fromB p) := by
  induction p generalizing ρ σ with
  | eq x y => rfl
  | mem x y => rfl
  | neg p ih => exact congrArg Formula.neg (ih ρ σ)
  | imp p q ih jh => exact impCongr (ih ρ σ) (jh ρ σ)
  | all z p ih =>
    let w := LTF.B.Fm.binder ρ z p
    change all 0 (indices (atBinder w σ)
        (fromB (p.rename (LTF.B.Fm.setAt ρ z w)))) =
      all 0 (indices (atBinder z (σ ∘ ρ)) (fromB p))
    apply congrArg (all 0)
    rw [ih]
    apply congrOnFree
    intro i hi
    by_cases same : i = z
    · simp [Function.comp_apply,LTF.B.Fm.setAt,atBinder,same]
    · have fresh : ρ i ≠ w := LTF.B.Fm.binder_fresh ρ hi same
      simp [Function.comp_apply,LTF.B.Fm.setAt,atBinder,same,fresh]

theorem subCAIndices (p : LTF.B.Fm) (x y : Nat) (σ : Nat → Nat) :
    indices σ (fromB (p.subCA x y)) =
      indices (LTF.B.Fm.setAt σ x (σ y)) (fromB p) := by
  rw [LTF.B.Fm.subCA,renameIndices]
  apply congrArg (fun env => indices env (fromB p))
  funext i
  by_cases same : i = x <;>
    simp [Function.comp_apply,LTF.B.Fm.setAt,same]

/-- The ordinary substitution needs its real free-for certificate,
but needs no bound on the destination name. -/
theorem changeSafe (p : Formula) (x y : Nat) (σ : Nat → Nat)
    (safe : p.allowed x y = true) :
    indices σ (p.change x y) =
      indices (LTF.B.Fm.setAt σ x (σ y)) p := by
  have s : (toB p).safe x y = true := (allowed_toB x y p).trans safe
  have h := subCAIndices (toB p) x y σ
  rw [LTF.B.Fm.subCA_eq_sub s,change_toB,OpenB.back,OpenB.back] at h
  exact h

/-- The full natural-number template is compared by its single free
argument, even if that argument is one of the template's old binders. -/
theorem naturalIndices (x y : Nat) (σ τ : Nat → Nat) (same : σ x = τ y) :
    indices σ (OperationSyntax.natural x) =
      indices τ (OperationSyntax.natural y) := by
  unfold OperationSyntax.natural
  rw [subCAIndices,subCAIndices]
  apply congrOnFree
  intro i hi
  by_cases zero : i = 0
  · subst i
    simpa [LTF.B.Fm.setAt] using same
  · have closed := LTF.B.ArithGraph.nat0_closed zero
    rw [closed] at hi
    contradiction

#print axioms renameIndices
#print axioms changeSafe
#print axioms naturalIndices
end LTF.B.FromTape.Body.Witness.Index
