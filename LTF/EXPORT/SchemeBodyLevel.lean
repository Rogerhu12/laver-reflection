import LTF.EXPORT.SchemeBodyFunction

/-! An implementation hierarchy graph also satisfies the independent
level formula at the same names. The rank clause is biconditional,
so the movement of the second witness is proved in both directions. -/
namespace LTF.EXPORT.SchemeBody
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (N)
open LTF.B (Fm)
open LTF.EXPORT.SchemeCode

private def succBody (a b j : Nat) :=
  iff (mem j b) (imp (neg (mem j a)) (eq j a))

def successor (a b j : Nat) := all j (succBody a b j)

def successName (a b : Nat) := if a = 7 ∨ b = 7 then a+b+8 else 7

def changeSucc (a b j : Nat) (aj : a ≠ j) (bj : b ≠ j) :
    Arrow (successor a b (successName a b)) (successor a b j) := by
  let i := successName a b
  have ai : a ≠ i := by unfold i successName; split <;> omega
  have bi : b ≠ i := by unfold i successName; split <;> omega
  have h : Seq [successor a b i] (all i (succBody a b i)) := Seq.top
  have k : Seq [successor a b i] (succBody a b j) := by
    simpa [succBody,iff,conj,change,ai,bi] using h.inst j rfl
  have g : Fresh j [successor a b i] := by
    by_cases e : j = i <;> simp [Fresh,successor,succBody,iff,conj,occurs,e,Ne.symm aj,Ne.symm bj]
  exact (Seq.gen j k g).intro.proof

private def rhsTail (n H : Nat) :=
  conj (entry (n+3) H (n+1) (n+2))
    (all (n+3) (imp (mem (n+3) n) (mem (n+3) (n+2))))

private def oldRhs (n H i : Nat) :=
  ex (n+1) (ex (n+2) (conj (mem (n+1) i) (rhsTail n H)))

private def newRhs (n H i : Nat) :=
  ex (n+1) (conj (mem (n+1) i) (ex (n+2) (rhsTail n H)))

private def oldRank (n H i a : Nat) :=
  all n (iff (mem n a) (oldRhs n H i))

private def newRank (n H i a : Nat) :=
  all n (iff (mem n a) (newRhs n H i))

private def rankStep (n H i a : Nat) (small : i < n) :
    Arrow (oldRank n H i a) (newRank n H i a) := by
  have fr : (mem (n+1) i).occurs (n+2) = false := by
    simp [occurs,show n+2 ≠ n+1 by omega,show n+2 ≠ i by omega]
  have f : Arrow (oldRhs n H i) (newRhs n H i) :=
    underEx (n+1) (moveOut (n+2) _ _ fr)
  have g : Arrow (newRhs n H i) (oldRhs n H i) :=
    underEx (n+1) (moveIn (n+2) _ _ fr)
  exact under n (both (contraCov (same (mem n a)) f) (contraCov g (same (mem n a))))

private def clauses (n H : Nat) (rule : Formula) :=
  all n (all (n+1) (imp (entry (n+2) H n (n+1)) rule))

private def oldStage (n a v : Nat) :=
  ex n (ex (n+1)
    (conj (successor a n (successName a n))
    (conj (oldFunction (n+2) (n+1) n)
    (conj (entry (n+2) (n+1) a v)
      (clauses (n+2) (n+1) (oldRank (n+4) (n+1) (n+2) (n+3)))))))

private def newStage (n a v : Nat) :=
  ex n (ex (n+1)
    (conj (successor a n (n+2))
    (conj (newFunction (n+2) (n+1) n)
    (conj (entry (n+2) (n+1) a v)
      (clauses (n+2) (n+1) (newRank (n+4) (n+1) (n+2) (n+3)))))))

private def transferStage (n a v : Nat) (small : a < n) :
    Arrow (oldStage n a v) (newStage n a v) := by
  have rank := rankStep (n+4) (n+1) (n+2) (n+3) (by omega)
  have allRanks := under (n+2) (under (n+3)
    (contraCov (same (entry (n+4) (n+1) (n+2) (n+3))) rank))
  exact underEx n (underEx (n+1)
    (both (changeSucc a n (n+2) (by omega) (by omega))
    (both (functionTo (n+2) (n+1) n (by omega))
    (both (same (entry (n+2) (n+1) a v)) allRanks))))

private def stageFormula (a v : Nat) : Reify.Exact (LaverReflection.level (N a) (N v)) :=
  Reify.syntaxKit.stage (l := N a) (v := N v) () ()

def levelAt (n a v : Nat) := (stageFormula a v (N n)).val

theorem levelCode (n a v : Nat) :
    (levelAt n a v).code = SchemeCode.read (LaverReflection.level (N a) (N v) (N n) 0) :=
  (stageFormula a v (N n)).property

private theorem readStage {n : Nat} (a v : Fin n) :
    fromB (B.EmbeddingFormula.rankStage a v).body = oldStage n a v := rfl

private theorem matchStage (n a v : Nat) :
    fromB (levelAt n a v) = newStage n a v := rfl

def level {n : Nat} (a v : Fin n) :
    Arrow (fromB (B.EmbeddingFormula.rankStage a v).body) (fromB (levelAt n a v)) := by
  rw [readStage,matchStage]
  exact transferStage n a v a.isLt

def domainStage : Arrow OpenB.domainStage (fromB (levelAt 6 1 3)) := level (1 : Fin 6) 3
def targetStage : Arrow OpenB.targetStage (fromB (levelAt 6 2 4)) := level (2 : Fin 6) 4

#check levelCode
#print axioms domainStage
#print axioms targetStage


def changeSuccBack (a b j : Nat) (aj : a ≠ j) (bj : b ≠ j) :
    Arrow (successor a b j) (successor a b (successName a b)) := by
  let i := successName a b
  have ai : a ≠ i := by unfold i successName; split <;> omega
  have bi : b ≠ i := by unfold i successName; split <;> omega
  have h : Seq [successor a b j] (all j (succBody a b j)) := Seq.top
  have k : Seq [successor a b j] (succBody a b i) := by
    simpa [succBody,iff,conj,change,aj,bj] using h.inst i rfl
  have g : Fresh i [successor a b j] := by
    by_cases e : i = j <;> simp [Fresh,successor,succBody,iff,conj,occurs,e,Ne.symm ai,Ne.symm bi]
  exact (Seq.gen i k g).intro.proof

private def rankBack (n H i a : Nat) (small : i < n) :
    Arrow (newRank n H i a) (oldRank n H i a) := by
  have fr : (mem (n+1) i).occurs (n+2) = false := by
    simp [occurs,show n+2 ≠ n+1 by omega,show n+2 ≠ i by omega]
  have f : Arrow (oldRhs n H i) (newRhs n H i) :=
    underEx (n+1) (moveOut (n+2) _ _ fr)
  have g : Arrow (newRhs n H i) (oldRhs n H i) :=
    underEx (n+1) (moveIn (n+2) _ _ fr)
  exact under n (both (contraCov (same (mem n a)) g) (contraCov f (same (mem n a))))

private def stageBack (n a v : Nat) (small : a < n) :
    Arrow (newStage n a v) (oldStage n a v) := by
  have rank := rankBack (n+4) (n+1) (n+2) (n+3) (by omega)
  have allRanks := under (n+2) (under (n+3)
    (contraCov (same (entry (n+4) (n+1) (n+2) (n+3))) rank))
  exact underEx n (underEx (n+1)
    (both (changeSuccBack a n (n+2) (by omega) (by omega))
    (both (functionFrom (n+2) (n+1) n (by omega))
    (both (same (entry (n+2) (n+1) a v)) allRanks))))

def levelBack {n : Nat} (a v : Fin n) :
    Arrow (fromB (levelAt n a v)) (fromB (B.EmbeddingFormula.rankStage a v).body) := by
  rw [readStage,matchStage]
  exact stageBack n a v a.isLt

def domainStageBack : Arrow (fromB (levelAt 6 1 3)) OpenB.domainStage :=
  levelBack (1 : Fin 6) 3

def targetStageBack : Arrow (fromB (levelAt 6 2 4)) OpenB.targetStage :=
  levelBack (2 : Fin 6) 4

#print axioms domainStageBack
#print axioms targetStageBack

end LTF.EXPORT.SchemeBody
