import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedScope
import LTF.EXPORT.SchemeBodyAlpha

/-! Produce the exact name certificates needed at a bounded node.
The second graph is the same formula with only its free output name
changed; its internal allocator is retained. -/
namespace LTF.EXPORT.Shared.Copies
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (BForm)

private theorem movedName (i w x : Nat) (different : i ≠ w) :
    i ≠ (if x = i then w else x) := by
  by_cases same : x = i
  · simpa [same] using different
  · simpa [same] using Ne.symm same

theorem changedOutside (p : Formula) (i w : Nat) (different : i ≠ w) :
    (p.change i w).occurs i = false := by
  induction p with
  | eq x y | mem x y =>
    simp only [change,occurs]
    simp [movedName i w x different,movedName i w y different]
  | neg p ih => exact ih
  | imp p q ih jh => simp [change,occurs,ih,jh]
  | all x p ih =>
    by_cases same : x = i
    · simp [change,occurs,same]
    · simp [change,occurs,same,ih]

theorem contextOutside (r d v : Nat) (above : d ≤ v) (different : v ≠ r) :
    (Environment.context r d).occurs v = false :=
  Environment.contextOutside r v different d (fun _ h => by omega)

theorem matrixOutside {n : Nat} (r d v : Nat) (p : BForm n)
    (above : d ≤ v) (different : v ≠ r) :
    (sharedMatrix r d p).occurs v = false := by
  unfold sharedMatrix
  rw [← occurs_toB,roundtrip]
  exact Shared.Scope.matrixOutside (LTF.A.encodeBd p) r d v different above

def scope {n : Nat} (r d : Nat) (p : BForm n) (value : Formula)
    (margin : d+1 < r) (fresh : value.occurs d = false) :
    Quantifiers.Scope d (d+1) (Environment.natural d) (sharedMatrix r (d+1) p) value where
  different := by omega
  valueOutside := fresh
  guardOutside := Environment.naturalOutside d (d+1) (by omega)
  resultOutside := matrixOutside r (d+1) (d+1) p (by omega) (by omega)

def scopeCopy {n : Nat} (r d w : Nat) (p : BForm n) (value : Formula)
    (margin : d+1 < r) (fresh : value.occurs d = false)
    (bound : value.bound ≤ w) (high : r < w) :
    Quantifiers.CopyScope d (d+1) w (Environment.context r d) (Environment.natural d)
      (sharedMatrix r (d+1) p) value (value.change (d+1) w) where
  base := scope r d p value margin fresh
  contextX := contextOutside r d d (by omega) (by omega)
  contextV := contextOutside r d (d+1) (by omega) (by omega)
  contextW := contextOutside r d w (by omega) (by omega)
  firstDifferent := by omega
  secondDifferent := by omega
  valueOutside := (SchemeBody.Index.unused value w (d+1) bound).1
  guardOutside := Environment.naturalOutside d w (by omega)
  resultOutside := matrixOutside r (d+1) w p (by omega) (by omega)
  copyOutside := changedOutside value (d+1) w (by omega)
  copyAllowed := (SchemeBody.Index.reversible value (d+1) w bound).2.1
  copyBack := (SchemeBody.Index.reversible value (d+1) w bound).2.2

def valueTotal {c n p : Formula} (z : Nat) (h : Tree (imp c (ex z (conj n p)))) :
    Tree (imp c (ex z p)) := by
  have input : Seq [conj n p] (conj n p) := Seq.top
  have project : Tree (imp (conj n p) p) := input.second.intro.proof
  exact SchemeBody.follow h (SchemeBody.underEx z project)

#print axioms changedOutside
#print axioms scopeCopy
#print axioms valueTotal
end LTF.EXPORT.Shared.Copies
