import LTF.EXPORT.SharedPrimitive
import LTF.B.FromTape.GraphTemplateIndex
import LTF.B.FromTape.IndexRename

/-! The actual raw half of Primitive.comparisonNames, including the
canonical guard. The three recursive graph comparisons come from the
independent GraphTemplate syntax; the formal graph is left to its own
scoped comparison. -/
namespace LTF.EXPORT.Shared.Primitive.RawIndex
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)

abbrev sourceEnv := atBinder 2 (atBinder 1 (atBinder 0 id))
abbrev targetEnv (z : Nat) := atBinder z (atBinder (z+2) (atBinder (z+1) id))

theorem firstImage (z : Nat) : sourceEnv 0 = targetEnv z (z+1) := by
  have a : z+1 ≠ z := by omega
  have b : z+1 ≠ z+2 := by omega
  simp [sourceEnv,targetEnv,atBinder,a,b]

theorem secondImage (z : Nat) : sourceEnv 1 = targetEnv z (z+2) := by
  have a : z+2 ≠ z := by omega
  simp [sourceEnv,targetEnv,atBinder,a]

theorem thirdImage (z : Nat) : sourceEnv 2 = targetEnv z z := by
  simp [sourceEnv,targetEnv,atBinder]

theorem comparison (k : Operations.Kind) (z : Nat) :
    indices sourceEnv (Operations.source k) =
      indices (targetEnv z) (Primitive.raw k z) := by
  cases k with
  | plus =>
    exact GraphTemplateIndex.addZIndices
      (x := 0) (y := 1) (z := 2) (n := 3)
      (x' := z+1) (y' := z+2) (z' := z) (m := z+3)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (firstImage z) (secondImage z) (thirdImage z)
  | times =>
    exact GraphTemplateIndex.mulZIndices
      (x := 0) (y := 1) (z := 2) (n := 3)
      (x' := z+1) (y' := z+2) (z' := z) (m := z+3)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (firstImage z) (secondImage z) (thirdImage z)
  | power =>
    exact GraphTemplateIndex.powZIndices
      (x := 0) (y := 1) (z := 2) (n := 3)
      (x' := z+1) (y' := z+2) (z' := z) (m := z+3)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (firstImage z) (secondImage z) (thirdImage z)

theorem closed (k : Operations.Kind) (z : Nat) :
    indices id (Operations.close3 0 1 2 (Operations.source k)) =
      indices id (Operations.close3 (z+1) (z+2) z (Primitive.raw k z)) :=
  congrArg (all 0) (congrArg (all 0) (congrArg (all 0) (comparison k z)))

private theorem zeroGuard : Iterate.Low.strong 0 = Environment.natural 0 := by
  have same : (LTF.B.X.natFm 0).subCA 0 0 = LTF.B.X.natFm 0 :=
    (LTF.B.Fm.subCA_eq_sub (LTF.B.Fm.safe_self 0 _)).trans (LTF.B.Fm.sub_self 0 _)
  exact congrArg fromB same.symm

/-- The raw guard at one is connected by its actual ordinary
substitution; capture-avoiding renaming is not expanded by reduction. -/
private theorem oneGuard : Iterate.Low.strong 1 = Environment.natural 1 := by
  have safe : (LTF.B.X.natFm 0).safe 0 1 = true := by decide
  have literal : (LTF.B.X.natFm 0).sub 0 1 = LTF.B.X.natFm 1 := rfl
  have same : (LTF.B.X.natFm 0).subCA 0 1 = LTF.B.X.natFm 1 :=
    (LTF.B.Fm.subCA_eq_sub safe).trans literal
  exact congrArg fromB same.symm

theorem guard (z : Nat) :
    indices sourceEnv Iterate.Low.guard =
      indices (targetEnv z) (Primitive.guard z) := by
  change indices sourceEnv (conj (Iterate.Low.strong 0) (Iterate.Low.strong 1)) =
    indices (targetEnv z) (conj (Environment.natural (z+1)) (Environment.natural (z+2)))
  apply Body.Normal.Indexed.conjIndices
  · exact (congrArg (indices sourceEnv) zeroGuard).trans
      (Body.Witness.Index.naturalIndices 0 (z+1) sourceEnv (targetEnv z) (firstImage z))
  · exact (congrArg (indices sourceEnv) oneGuard).trans
      (Body.Witness.Index.naturalIndices 1 (z+2) sourceEnv (targetEnv z) (secondImage z))

#print axioms comparison
#print axioms closed
#print axioms guard
end LTF.EXPORT.Shared.Primitive.RawIndex
