import LTF.B.FromTape.IndexRename
import LTF.EXPORT.SchemeBodyIndex
import LTF.EXPORT.SharedEnvironment

/-! The two existing index readers agree structurally. Export may use
the common capture-avoiding and free-support lemmas through its original
Index API without changing any consumer's certificate type. -/
namespace LTF.EXPORT.SchemeBody.Index
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private theorem impCongr {p q r s : Formula} (a : p = q) (b : r = s) :
    imp p r = imp q s := by
  cases a
  cases b
  rfl

theorem commonIndices (σ : Nat → Nat) (p : Formula) :
    indices σ p = LTF.B.FromTape.Body.Witness.Index.indices σ p := by
  induction p generalizing σ with
  | eq x y => rfl
  | mem x y => rfl
  | neg p ih => exact congrArg Formula.neg (ih σ)
  | imp p q ih jh => exact impCongr (ih σ) (jh σ)
  | all i p ih => exact congrArg (all 0) (ih (atBinder i σ))

theorem congrFree (p : Formula) (σ τ : Nat → Nat)
    (h : ∀ i, p.occurs i = true → σ i = τ i) :
    indices σ p = indices τ p :=
  (commonIndices σ p).trans
    ((LTF.B.FromTape.Body.Witness.Index.congrFree p σ τ h).trans
      (commonIndices τ p).symm)

theorem renameIndices (p : LTF.B.Fm) (ρ σ : Nat → Nat) :
    indices σ (fromB (p.rename ρ)) = indices (σ ∘ ρ) (fromB p) :=
  (commonIndices σ _).trans
    ((LTF.B.FromTape.Body.Witness.Index.renameIndices p ρ σ).trans
      (commonIndices (σ ∘ ρ) _).symm)

theorem subCAIndices (p : LTF.B.Fm) (x y : Nat) (σ : Nat → Nat) :
    indices σ (fromB (p.subCA x y)) =
      indices (LTF.B.Fm.setAt σ x (σ y)) (fromB p) :=
  (commonIndices σ _).trans
    ((LTF.B.FromTape.Body.Witness.Index.subCAIndices p x y σ).trans
      (commonIndices (LTF.B.Fm.setAt σ x (σ y)) _).symm)

theorem changeSafe (p : Formula) (x y : Nat) (σ : Nat → Nat)
    (safe : p.allowed x y = true) :
    indices σ (p.change x y) =
      indices (LTF.B.Fm.setAt σ x (σ y)) p :=
  (commonIndices σ _).trans
    ((LTF.B.FromTape.Body.Witness.Index.changeSafe p x y σ safe).trans
      (commonIndices (LTF.B.Fm.setAt σ x (σ y)) _).symm)

theorem naturalIndices (x y : Nat) (σ τ : Nat → Nat) (same : σ x = τ y) :
    indices σ (LTF.EXPORT.Shared.Environment.natural x) =
      indices τ (LTF.EXPORT.Shared.Environment.natural y) :=
  (commonIndices σ _).trans
    ((LTF.B.FromTape.Body.Witness.Index.naturalIndices x y σ τ same).trans
      (commonIndices τ _).symm)

#print axioms commonIndices
#print axioms renameIndices
#print axioms naturalIndices
end LTF.EXPORT.SchemeBody.Index
