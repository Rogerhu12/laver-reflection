import LTF.D.EdgeSupply

/-! Obtain all scalar readings from the columns. The ten numerical
inputs apart from k are the common table and level, the base and path
blocks, T, the row P and the four source blocks L,U,R,V. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (column orbit edge usable chain radix tableOK)
open LTF.D.Internal.Path (height penultimate)
open LTF.D.Internal.Block

variable {n : Nat} {Γ : Context n} {H s M U V B k : Term n}

def twoReads (s U i j : Term n) : Form n :=
  .ex (.ex (.and (readF s.lift.lift U.lift.lift i.lift.lift (var 1))
    (readF s.lift.lift U.lift.lift j.lift.lift (var 0))))

theorem baseReads (h : Proof Γ (column (height k) s B)) :
    Proof Γ (twoReads s B (penultimate k) (height k)) := by
  let p := second s.lift B.lift (penultimate k.lift) (var 0)
  let q := readings s.lift.lift B.lift.lift (penultimate k.lift.lift) (var 1) (var 0)
  apply withWitness (readPair h (selfNext (penultimate k)))
  apply withWitness (Proof.here p (raiseCtx Γ))
  have j := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact .pair j.fst j.snd.fst

theorem endReads (h : Proof Γ (edge H s M U V)) :
    Proof Γ (twoReads s U (num 0) H) := by
  let p := edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)
  let q := edgeBody H.lift.lift s.lift.lift M.lift.lift U.lift.lift V.lift.lift (var 1) (var 0)
  apply withWitness (p := p) h
  apply withWitness (Proof.here p (raiseCtx Γ))
  have j := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact .pair j.fst j.snd.fst

theorem liftDigit (s U i : Term n) :
    (atDigit s U i).lift = atDigit s.lift U.lift i.lift := by
  simp only [atDigit, Form.lift, Form.ex, Form.sub, readSub, upTerm, Term.sub, shiftEq] <;> rfl

theorem targetRead (h : Proof Γ (edge H s M U V)) : Proof Γ (atDigit s V (num 0)) := by
  let p := edgeRest H.lift s.lift M.lift U.lift V.lift (var 0)
  let q := edgeBody H.lift.lift s.lift.lift M.lift.lift U.lift.lift V.lift.lift (var 1) (var 0)
  apply Proof.exE (p := p) h
  rw [liftDigit]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [liftDigit]
  have j := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  apply withWitness j.snd.snd.fst
  exact .fst (.here _ _)

def track (k s M B X T P : Term n) : Form n :=
  let H := height k
  let len := Laver.Arith.next k
  .and (tableOK s M) (.and (readF (radix s H) X (num 0) T)
    (.and (column H s B) (.and (orbit H s M B)
      (.and (usable len H s M B X) (chain len H s M P X)))))

def strip (H s M L U T : Term n) : Form n :=
  .and (column H s L) (.and (column H s U) (.and (edge H s M L U) (edge H s M U T)))

def fixedBefore (s M P L : Term n) : Form n :=
  .all (.imp (readF s.lift L.lift (num 0) (var 0))
    (fixesF s.lift M.lift P.lift (var 0)))

def blockTest (k s M B X T P L U R V : Term n) : Form n :=
  let H := height k
  .and (track k s M B X T P)
    (.and (strip H s M L U T) (.and (strip H s M R V T)
      (.and (edge H s M B L) (.and (edge H s M U R)
        (.and (.lt P (two s)) (.and (fixedBefore s M P L)
          (.and (transport H s M P L R) (transport H s M P U V))))))))

def blocks : Form 11 :=
  blockTest (var 10) (var 7) (var 6) (var 8) (var 9) (var 5) (var 4)
    (var 3) (var 2) (var 1) (var 0)

end LTF.D.Internal.Coordinates
