import LTF.D.Origin

/-! Strengthen the reachability statement at the chosen height without
postulating any of the column tests. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Path (height baseData startData raiseOK coordinateProof)
open LTF.D.Internal.Coordinates (numeralBound withWitness readings reindex)

variable {n : Nat} {Γ : Context n} {k s M B : Term n}

def anchored (k s M B : Term n) :=
  Form.and (baseData k s M B)
    (.and (readF s B (num 1) (num 1))
      (.and (.lt (num 1) s) (readings s B (num 0) (num 0) (num 1))))

theorem anchor (f : Proof Γ (tableOK s M)) (d : Proof Γ (baseData k s M B)) :
    Proof Γ (anchored k s M B) := by
  have w : Proof Γ (Path.walk s B s M (height k)) := d.snd.snd.fst
  have r := firstRead f w (numeralBound 0 5 (by decide) d.fst.fst)
  have a : Proof Γ (.lt (num 1) s) := r.fst
  have b : Proof Γ (.lt (num 0) (num 1)) :=
    rightLt (selfNext (num 0)) (sym (.base (.numeral 0)))
  exact .pair d (.pair r (.pair a (.pair w.fst
    (.pair (reindex r (.base (.numeral 0))) b))))

def anchoredAt (k s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (anchored k.lift s.lift M.lift (var 0)))

theorem anchoredOpen (k s M : Term n) :
    Proof [] (.imp (startData k s M) (anchoredAt k s M)) := by
  let p := baseData k.lift s.lift M.lift (var 0)
  have h := Proof.here (startData k s M) []
  have r := anchor (k := k.lift) (B := var 0) ((raiseOK h.fst).more p)
    (Proof.here p (raiseCtx [startData k s M]))
  exact .intro (.pair h.fst (withWitness h.snd r))

def anchoredSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (anchoredAt (var 2) (var 1) (var 0)))))

theorem anchoredProof : PA anchoredSentence := by
  apply Proof.intro
  apply Proof.gen
  have h := ((coordinateProof.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx (anchoredOpen (var 2) (var 1) (var 0) (n := 3)))).closed.mp h

end LTF.D.Internal.Exact
