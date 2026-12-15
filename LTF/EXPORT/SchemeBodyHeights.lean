import LTF.EXPORT.SchemeBodyCritical
import LTF.EXPORT.SchemeBodyAlpha
import LTF.EXPORT.SchemeBodyNatural

/-! Reassemble the implementation witnesses from the independently
named omega, two heights, levels, elementary map and critical chain. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

variable {p q r : Formula}

private def specializeAt (i : Nat) (a : Arrow p q)
    (ok : (imp p q).allowed 0 i = true) : Arrow (p.change 0 i) (q.change 0 i) := by
  have u : Seq [] (all 0 (imp p q)) := ⟨.generalize 0 a⟩
  exact (u.inst i ok).proof

def guard (x n : Nat) :=
  all n (imp (conj
    (ex (n+1) (conj (mem (n+1) n) (all (n+2) (neg (mem (n+2) (n+1))))))
    (all (n+1) (imp (mem (n+1) n) (ex (n+2) (conj (mem (n+2) n)
      (successor (n+1) (n+2) (n+3))))))) (mem x n))

private def formalAt (i : Nat) := Natural.formal.change 0 i
private def originalAt (i : Nat) := Natural.original.change 0 i

private theorem readSub (p : Fm) (i j : Nat) :
    fromB (p.sub i j) = (fromB p).change i j := by
  have h := change_toB i j (fromB p)
  rw [roundtrip] at h
  exact (congrArg fromB h).trans (OpenB.back _)

private theorem readNatural {n : Nat} (i : Fin n)
    (safe : (B.X.natFm 0).safe 0 i.val = true) :
    fromB (B.ArithGraph.natural i).body = formalAt i.val := by
  change fromB ((B.X.natFm 0).subCA 0 i.val) =
    (fromB ((B.X.natFm 0).subCA 0 0)).change 0 i.val
  rw [B.Fm.subCA_eq_sub safe,
    B.Fm.subCA_eq_sub (B.Fm.safe_self 0 (B.X.natFm 0)),B.Fm.sub_self]
  exact readSub _ _ _

private def toGuard (i j : Nat)
    (ok : (imp Natural.formal Natural.original).allowed 0 i = true)
    (check : Index.indices id (originalAt i) = Index.indices id (guard i j)) :
    Arrow (formalAt i) (guard i j) :=
  follow (specializeAt i Natural.towardsOriginal ok) (Index.sound check)

private def fromGuard (i j : Nat)
    (ok : (imp Natural.original Natural.formal).allowed 0 i = true)
    (check : Index.indices id (guard i j) = Index.indices id (originalAt i)) :
    Arrow (guard i j) (formalAt i) :=
  follow (Index.sound check) (specializeAt i Natural.towardsFormal ok)

def natural4 : Arrow (formalAt 4) (guard 4 5) := toGuard 4 5 (by decide) rfl
def natural4Back : Arrow (guard 4 5) (formalAt 4) := fromGuard 4 5 (by decide) rfl

/-- This is the other use of naturalness, at the universal name
for the arity of a set-theoretic assignment. -/
def natural6 : Arrow (fromB (B.ArithGraph.natural (6 : Fin 7)).body) (guard 6 7) := by
  rw [readNatural (6 : Fin 7) (by decide)]
  exact toGuard 6 7 (by decide) rfl

def natural6Back : Arrow (guard 6 7)
    (fromB (B.ArithGraph.natural (6 : Fin 7)).body) := by
  rw [readNatural (6 : Fin 7) (by decide)]
  exact fromGuard 6 7 (by decide) rfl

private def omegaFormula (w : Nat) : Reify.Exact (LaverReflection.omegaZ (N w)) :=
  Reify.syntaxKit.omegaSet (a := N w) ()

def omegaAt (n w : Nat) := (omegaFormula w (N n)).val

theorem omegaCode (n w : Nat) :
    (omegaAt n w).code = SchemeCode.read (LaverReflection.omegaZ (N w) (N n) 0) :=
  (omegaFormula w (N n)).property

def omegaData := conj (mem 3 1) (fromB (omegaAt 4 3))

private theorem readOmega :
    fromB (omegaAt 4 3) = all 4 (iff (mem 4 3) (guard 4 5)) := rfl

private theorem aboveParts :
    OpenB.aboveω = ex 3 (conj (mem 3 1)
      (all 4 (iff (mem 4 3) (fromB (B.ArithGraph.natural (4 : Fin 5)).body)))) := rfl

private theorem readAbove :
    OpenB.aboveω = ex 3 (conj (mem 3 1) (all 4 (iff (mem 4 3) (formalAt 4)))) := by
  rw [aboveParts,readNatural (4 : Fin 5) (by decide)]
  rfl

def above : Arrow OpenB.aboveω (ex 3 omegaData) := by
  rw [readAbove,omegaData,readOmega]
  exact underEx 3 (both (same _) (under 4 (both
    (contraCov (same _) natural4) (contraCov natural4Back (same _)))))


def aboveBack : Arrow (ex 3 omegaData) OpenB.aboveω := by
  rw [readAbove,omegaData,readOmega]
  exact underEx 3 (both (same _) (under 4 (both
    (contraCov (same _) natural4Back) (contraCov natural4 (same _)))))

private def alignedBody :=
  conj (fromB (omegaAt 4 3)) (conj (fromB (limitAt 1 3)) (conj (fromB (limitAt 2 3))
    (conj (mem 3 1) (conj (mem 1 2) (ex 3 (ex 4 (ex 5 structures)))))))

def aligned := ex 3 (ex 1 (ex 2 alignedBody))

private def rightConj : Formula → Formula
  | .neg (.imp _ (.neg b)) => b
  | p => p

private theorem literal :
    fromB implementationWitnesses = ex 1 (ex 2 OpenB.heights) := by
  have h := OpenB.exact_matrix
  rw [implementationSplit] at h
  exact congrArg rightConj h

theorem witnessesFree (i : Nat) (hi : i ≠ 0) :
    (fromB implementationWitnesses).occurs i = false := by
  rw [← occurs_toB,roundtrip]
  have h := B.embedding.closed i hi
  rw [implementationSplit] at h
  simp only [B.Fm.free,Bool.or_eq_false_iff] at h
  exact h.2

private def fromAlignedBody
    (element : Arrow (fromB (elementaryAt 6 5 3 4)) OpenB.elementary) :
    Seq [alignedBody] (fromB implementationWitnesses) := by
  have h : Seq [alignedBody] alignedBody := Seq.top
  have low := (Seq.mp.liftTree lowBack).mp h.second.first
  have high := (Seq.mp.liftTree highBack).mp h.second.second.first
  have omega := (Seq.mp.liftTree aboveBack).mp
    (Seq.witness 3 (h.second.second.second.first.pair h.first))
  have levels := (Seq.mp.liftTree (underEx 3 (underEx 4 (underEx 5 (structureBack element))))).mp
    h.second.second.second.second.second
  rw [literal]
  exact Seq.witness 1 (Seq.witness 2
    (low.pair (high.pair (omega.pair (h.second.second.second.second.first.pair levels)))))

def alignedBack (element : Arrow (fromB (elementaryAt 6 5 3 4)) OpenB.elementary) :
    Arrow aligned (fromB implementationWitnesses) := by
  have r := OpenB.hide 2 (fromAlignedBody element) (by simp [Fresh]) (witnessesFree 2 (by decide))
  have l := OpenB.hide 1 r (by simp [Fresh]) (witnessesFree 1 (by decide))
  have w := OpenB.hide 3 l (by simp [Fresh]) (witnessesFree 3 (by decide))
  exact w.intro.proof

#print axioms natural6
#print axioms aboveBack
#print axioms alignedBack

end LTF.EXPORT.SchemeBody
