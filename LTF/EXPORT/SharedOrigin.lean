import LTF.EXPORT.SharedFormulaSyntax
import LTF.EXPORT.SharedAtoms
import LTF.EXPORT.SchemeBodyAlpha

/-! Normalize the actual fixed source formula by finite, checked
syntax. Logical conversion of existential and variable graphs is
separate from equality of bound-name index forms. -/
namespace LTF.EXPORT.Shared.Origin
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term BForm)
open LTF.EXPORT.SchemeBody (Arrow Convert)
open LTF.EXPORT.SchemeBody.Index (indices)

def rawBound {n : Nat} (r d : Nat) (t : Term n) : Formula :=
  Atoms.variableSource .membership d (d+1) (d+2) (formalValue r d t (d+2))

def rawMatrix {n : Nat} (r d : Nat) : BForm n → Formula
  | .eq t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (eq d (d+1)))))
  | .lt t u => ex d (ex (d+1)
      (conj (formalValue r d t d) (conj (formalValue r d u (d+1)) (mem d (d+1)))))
  | .neg p => neg (rawMatrix r d p)
  | .imp p q => imp (rawMatrix r d p) (rawMatrix r d q)
  | .and p q => conj (rawMatrix r d p) (rawMatrix r d q)
  | .all t p => all d (imp (Environment.natural d)
      (imp (rawBound r d t) (rawMatrix r (d+1) p)))
  | .ex t p => neg (all d (imp (Environment.natural d)
      (neg (conj (rawBound r d t) (rawMatrix r (d+1) p)))))

def rawBlocks {n : Nat} (r d : Nat) : Nat → BForm n → Formula
  | 0,p => rawMatrix r d p
  | k+1,p => neg (all d (imp (Environment.natural d) (neg (rawBlocks r (d+1) k p))))

def rawBody (r : Nat) : Formula := rawBlocks r 0 2 Laver.Arith.matrix

private def doubleIntro (p : Formula) : Arrow p (neg (neg p)) := by
  have yes : Seq [neg p,p] p := Seq.top.weak
  have no : Seq [neg p,p] (neg p) := Seq.top
  exact (Seq.deny yes no).intro.proof

def compact (x : Nat) (p q : Formula) :
    Convert (neg (all x (imp p (neg q)))) (ex x (conj p q)) :=
  ⟨SchemeBody.compact x p q,
    SchemeBody.negate (SchemeBody.under x (doubleIntro (imp p (neg q))))⟩

def boundReady {n : Nat} (r d : Nat) (t : Term n) : Bool :=
  !(formalValue r d t (d+2)).occurs (d+1) &&
    decide (indices id (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
      indices id (Quantifiers.bound d (d+1) (formalValue r d t (d+1))))

def convertBound {n : Nat} (r d : Nat) (t : Term n)
    (checked : boundReady r d t = true) :
    Convert (rawBound r d t) (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) := by
  obtain ⟨free,same⟩ := Bool.and_eq_true_iff.mp checked
  have fresh : (formalValue r d t (d+2)).occurs (d+1) = false := by
    simpa using free
  have identical : indices id (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) =
      indices id (Quantifiers.bound d (d+1) (formalValue r d t (d+1))) :=
    of_decide_eq_true same
  have forward : Arrow (rawBound r d t)
      (Quantifiers.bound d (d+2) (formalValue r d t (d+2))) :=
    Atoms.variableForward .membership d (d+1) (d+2) _
      (by omega) (by omega) fresh
  have backward : Arrow (Quantifiers.bound d (d+2) (formalValue r d t (d+2)))
      (rawBound r d t) :=
    Atoms.variableBackward .membership d (d+1) (d+2) _
      (by omega) (by omega) (by omega) fresh
  exact ⟨SchemeBody.follow forward (SchemeBody.Index.sound identical),
    SchemeBody.follow (SchemeBody.Index.sound identical.symm) backward⟩

def ready {n : Nat} (r d : Nat) : BForm n → Bool
  | .eq _ _ | .lt _ _ => true
  | .neg p => ready r d p
  | .imp p q | .and p q => ready r d p && ready r d q
  | .all t p | .ex t p => boundReady r d t && ready r (d+1) p

def convertMatrix {n : Nat} (r d : Nat) (p : BForm n)
    (checked : ready r d p = true) : Convert (rawMatrix r d p) (sourceMatrix r d p) := by
  induction p generalizing d with
  | eq t u => exact Convert.refl _
  | lt t u => exact Convert.refl _
  | neg p ih => exact (ih d checked).flip
  | imp p q ih jh =>
    have parts := Bool.and_eq_true_iff.mp checked
    exact (ih d parts.1).imply (jh d parts.2)
  | and p q ih jh =>
    have parts := Bool.and_eq_true_iff.mp checked
    exact (ih d parts.1).pair (jh d parts.2)
  | all t p ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    exact Convert.forallAt d
      ((Convert.refl (Environment.natural d)).imply
        ((convertBound r d t parts.1).imply (ih (d+1) parts.2)))
  | ex t p ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    have graph := (convertBound r d t parts.1).pair (ih (d+1) parts.2)
    have inside := (Convert.refl (Environment.natural d)).pair graph
    exact (compact d (Environment.natural d)
      (conj (rawBound r d t) (rawMatrix r (d+1) p))).chain (Convert.existsAt d inside)

def blocksReady {n : Nat} (r d : Nat) : Nat → BForm n → Bool
  | 0,p => ready r d p
  | k+1,p => blocksReady r (d+1) k p

def convertBlocks {n : Nat} (r d k : Nat) (p : BForm n)
    (checked : blocksReady r d k p = true) :
    Convert (rawBlocks r d k p) (sourceBlocks r d k p) := by
  induction k generalizing d with
  | zero => exact convertMatrix r d p checked
  | succ k ih =>
    have child := ih (d+1) checked
    exact (compact d (Environment.natural d) (rawBlocks r (d+1) k p)).chain
      (Convert.existsAt d ((Convert.refl (Environment.natural d)).pair child))

def shifted : Formula := fromB (B.sigmaHat.body.subCA 0 Shared.parameter)

/-- These certificates concern only the fixed finite syntax. Their
soundness is the proof-producing converter above and Index.sound. -/
private theorem fixedReady : blocksReady Shared.parameter 0 2 Laver.Arith.matrix = true := by
  decide +kernel

private theorem fixedIndices :
    indices id shifted = indices id (rawBody Shared.parameter) := by
  decide +kernel

def normalized : Convert (rawBody Shared.parameter) (sourceBody Shared.parameter) :=
  convertBlocks Shared.parameter 0 2 Laver.Arith.matrix fixedReady

def forward : Arrow shifted (sourceBody Shared.parameter) :=
  SchemeBody.follow (SchemeBody.Index.sound fixedIndices) normalized.toTarget

def backward : Arrow (sourceBody Shared.parameter) shifted :=
  SchemeBody.follow normalized.toSource (SchemeBody.Index.sound fixedIndices.symm)

#print axioms convertMatrix
#print axioms convertBlocks
#print axioms forward
#print axioms backward
end LTF.EXPORT.Shared.Origin
