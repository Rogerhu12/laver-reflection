import LTF.B.FromTape.WitnessCritical
import LTF.B.FromTape.WitnessAlpha

/-! Move the omega witness out of the two height quantifiers.
Name 3 is available outside the left rank witness. The two scopes
for name 3 remain disjoint when forming the new conjunction. -/
namespace LTF.B.FromTape.Body.Witness
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)

variable {p q r : Formula}

def follow (a : Arrow p q) (b : Arrow q r) : Arrow p r := by
  have h : Seq [p] q := (Seq.mp.liftTree a).mp Seq.top
  exact ((Seq.mp.liftTree b).mp h).intro.proof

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
def natural6Back : Arrow (guard 6 7)
    (fromB (B.ArithGraph.natural (6 : Fin 7)).body) := by
  rw [readNatural (6 : Fin 7) (by decide)]
  exact fromGuard 6 7 (by decide) rfl

private def omegaFormula (w : Nat) : Reify.Exact (LaverReflection.omegaZ (N w)) :=
  Reify.syntaxKit.omegaSet (a := N w) ()

def omegaAt (n w : Nat) := (omegaFormula w (N n)).val

theorem omegaCode (n w : Nat) :
    (omegaAt n w).code = Body.read (LaverReflection.omegaZ (N w) (N n) 0) :=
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

def aligned := ex 3 (ex 1 (ex 2
  (conj (fromB (omegaAt 4 3)) (conj (fromB (limitAt 1 3)) (conj (fromB (limitAt 2 3))
    (conj (mem 3 1) (conj (mem 1 2) (ex 3 (ex 4 (ex 5 structures))))))))))

private theorem freshHeight : Fresh 3 [OpenB.heights] := by
  have h := OpenB.bound3 3 (Nat.le_refl 3)
  have a := h OpenB.low (by simp [OpenB.prefix3])
  have b := h OpenB.high (by simp [OpenB.prefix3])
  have c := h OpenB.aboveω (by simp [OpenB.prefix3])
  have d := h OpenB.increasing (by simp [OpenB.prefix3])
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  simp [OpenB.heights,conj,ex,occurs,a,b,c,d]

def fromHeights (e : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4))) :
    Seq [OpenB.heights] aligned := by
  have h : Seq [OpenB.heights] OpenB.heights := Seq.top
  have a := (Seq.mp.liftTree low).mp h.first
  have b := (Seq.mp.liftTree high).mp h.second.first
  have w := (Seq.mp.liftTree above).mp h.second.second.first
  have i : Seq [OpenB.heights] (mem 1 2) := h.second.second.second.first
  have v := (Seq.mp.liftTree (underEx 3 (underEx 4 (underEx 5 (structureStep e))))).mp
    h.second.second.second.second
  have k : Seq [omegaData,OpenB.heights] omegaData := Seq.top
  have g : Seq [omegaData,OpenB.heights] aligned := Seq.witness 3 (Seq.witness 1
    (Seq.witness 2 (k.second.pair (a.weak.pair (b.weak.pair (k.first.pair (i.pair v).weak))))))
  exact Seq.obtainEx w g freshHeight (by simp [aligned,ex,occurs])

private def rightConj : Formula → Formula
  | .neg (.imp _ (.neg b)) => b
  | p => p

private theorem literal : fromB Body.witnesses = ex 1 (ex 2 OpenB.heights) := by
  have h := OpenB.exact_matrix
  rw [Body.split] at h
  exact congrArg rightConj h

def extracted (e : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4))) :
    Arrow (fromB Body.witnesses) aligned := by
  have r := OpenB.hide 2 (fromHeights e) (by simp [Fresh]) (by simp [aligned,ex,occurs])
  have l := OpenB.hide 1 r (by simp [Fresh]) (by simp [aligned,ex,occurs])
  rw [literal]
  exact l.intro.proof

def reassemble (e : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4)))
    (rename : Arrow aligned (fromB Reify.matrix)) : Tree Reify.requirement :=
  Tree.mp (.leaf (.const _ (fromB Body.natural))) (follow (extracted e) rename)

open LTF.A.Model

theorem viaAligned {M : Type} [Ops M] [IsPA M]
    (e : Arrow OpenB.elementary (fromB (elementaryAt 6 5 3 4)))
    (rename : Arrow aligned (fromB Reify.matrix)) :
    Implies (num B.embedding.body.code : M) Source.embeddingCode :=
  Reify.viaTree (reassemble e rename)

#check omegaCode
#print axioms above
#print axioms extracted
#print axioms viaAligned

end LTF.B.FromTape.Body.Witness
