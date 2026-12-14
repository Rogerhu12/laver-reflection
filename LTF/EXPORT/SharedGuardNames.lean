import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedOperations
import LTF.B.FromTape.GraphTemplateIndex
import LTF.B.FromTape.IndexRename

/-! Relocate the existing two pure-ZF natural-number conversions.
Only the free argument and its fresh raw allocator are compared;
neither large natural predicate is reduced by a whole-formula check. -/
namespace LTF.EXPORT.Shared.GuardNames
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.B.FromTape.Body.Witness.Index (indices atBinder)
open LTF.B.FromTape.Body.Normal.Indexed (allIndices impIndices)

private theorem canonicalFormal : Operations.formalNatural = Environment.natural 0 := by
  have same : (LTF.B.X.natFm 0).subCA 0 0 = LTF.B.X.natFm 0 :=
    (LTF.B.Fm.subCA_eq_sub (LTF.B.Fm.safe_self 0 _)).trans (LTF.B.Fm.sub_self 0 _)
  exact congrArg fromB same.symm

theorem formalNames (x : Nat) :
    indices (atBinder 0 id) Operations.formalNatural =
      indices (atBinder x id) (Environment.natural x) :=
  (congrArg (indices (atBinder 0 id)) canonicalFormal).trans
    (LTF.B.FromTape.Body.Witness.Index.naturalIndices 0 x
      (atBinder 0 id) (atBinder x id) (by simp [atBinder]))

theorem rawNames (x m : Nat) (fresh : x < m) :
    indices (atBinder 0 id) Operations.rawNatural =
      indices (atBinder x id) (rawNatural x m) :=
  LTF.B.FromTape.GraphTemplateIndex.natZIndices
    (σ := atBinder 0 id) (τ := atBinder x id)
    (x := 0) (x' := x) (n := 1) (m := m)
    (by decide) fresh (by simp [atBinder])

theorem forwardNames (x m : Nat) (fresh : x < m) :
    indices id (all 0 (imp Operations.formalNatural Operations.rawNatural)) =
      indices id (all x (imp (Environment.natural x) (rawNatural x m))) :=
  allIndices (impIndices (formalNames x) (rawNames x m fresh))

theorem backwardNames (x m : Nat) (fresh : x < m) :
    indices id (all 0 (imp Operations.rawNatural Operations.formalNatural)) =
      indices id (all x (imp (rawNatural x m) (Environment.natural x))) :=
  allIndices (impIndices (rawNames x m fresh) (formalNames x))

/-- The original naturalReverse proof, at the requested free name
and the actual raw template's fresh working name. -/
def forward (x m : Nat) (fresh : x < m) :
    Tree (imp (Environment.natural x) (rawNatural x m)) :=
  Operations.place1 x Operations.naturalReverse (forwardNames x m fresh)

/-- The original naturalForward proof in the reverse direction. -/
def backward (x m : Nat) (fresh : x < m) :
    Tree (imp (rawNatural x m) (Environment.natural x)) :=
  Operations.place1 x Operations.naturalForward (backwardNames x m fresh)

#check forward
#check backward
#print axioms formalNames
#print axioms rawNames
#print axioms forwardNames
#print axioms backwardNames
#print axioms forward
#print axioms backward
end LTF.EXPORT.Shared.GuardNames
