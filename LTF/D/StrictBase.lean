import LTF.D.AllLevels

/-! Produce a strict origin column at the prescribed internal length.
Its terminal readings are witnesses of the actual orbit. Every choice
of target above its last coordinate therefore admits zero. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK column)
open LTF.D.Internal.Path (height penultimate walk raiseOK)
open LTF.D.Internal.Coordinates (readings readPair second withWitness)
variable {n : Nat} {Γ : Context n} {k s M B : Term n}

def lastGap (k s B : Term n) : Form n :=
  .ex (.ex (.and (readings s.lift.lift B.lift.lift (penultimate k.lift.lift) (var 1) (var 0))
    (fitsAfter (var 1) (var 0))))

theorem gapOfColumn (v : Proof Γ (column (height k) s B)) : Proof Γ (lastGap k s B) := by
  let p := second s.lift B.lift (penultimate k.lift) (var 0)
  let q := readings s.lift.lift B.lift.lift (penultimate k.lift.lift) (var 1) (var 0)
  apply withWitness (p := p) (readPair v (selfNext (penultimate k)))
  apply withWitness (p := q) (Proof.here p (raiseCtx Γ))
  have e := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact .pair e (zeroAfter (x := var 1) (y := var 0) e.snd.snd)

def baseColumn (k s M B : Term n) :=
  Form.and (anchored k s M B) (.and (column (height k) s B) (lastGap k s B))

def baseAt (k s M : Term n) :=
  Form.and (tableOK s M) (.ex (baseColumn k.lift s.lift M.lift (var 0)))

theorem strictAt (u : Proof Γ (allLevels n)) (h : Proof Γ (anchoredAt k s M)) :
    Proof Γ (baseAt k s M) := by
  let p := anchored k.lift s.lift M.lift (var 0)
  have r := Proof.here p (raiseCtx Γ)
  have w : Proof (p :: raiseCtx Γ) (walk s.lift (var 0) s.lift M.lift (height k.lift)) :=
    r.fst.snd.snd.fst
  have v := strictColumn ((raiseLevels u).more p) ((raiseOK h.fst).more p) w
  exact .pair h.fst (withWitness h.snd (.pair r (.pair v (gapOfColumn v))))

def baseSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (baseAt (var 2) (var 1) (var 0)))))

theorem baseProof : PA baseSentence := by
  apply Proof.intro
  apply Proof.gen
  let p := anchoredAt (var 2 : Term 3) (var 1) (var 0)
  have u := raiseLevels ((levelsProof.more ltSentence).mp (.here _ _))
  have h := ((anchoredProof.more ltSentence).mp (.here _ _)).fresh
  apply withWitness (p := .ex p) h
  apply withWitness (p := p) (Proof.here (.ex p) (raiseCtx (raiseCtx [ltSentence])))
  exact strictAt ((raiseLevels ((raiseLevels u).more (.ex p))).more p) (Proof.here p _)

end LTF.D.Internal.Exact
