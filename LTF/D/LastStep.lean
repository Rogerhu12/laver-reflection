import LTF.D.HalfTable
import LTF.D.OriginData

/-! Connect the last transition of the same internal orbit to the
midpoint test and the admission predicate used by the checker. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Path (penultimate crossing hop destination raiseOK)
open LTF.D.Internal.Coordinates (withWitness actionLift)

variable {n : Nat} {Γ : Context n} {s M N B x y i : Term n}

theorem increaseHere (h : Proof Γ (actionF s M (num 1) x y)) (b : Proof Γ (.lt x y)) :
    Proof Γ (increases s M (num 1) x) := by
  let p := actionF s.lift M.lift (num 1) x.lift (var 0)
  have t := shiftProof h
  rw [actionLift] at t
  have e := single (t.more p) (Proof.here p _)
  exact .gen (.intro (rightLt ((shiftLess b).more p) e))

theorem atImage (f : Proof Γ (tableOK s M)) (r : Proof Γ (actionF s M (num 1) x y))
    (l : Proof Γ (tableOK (Laver.Arith.next x) N)) :
    Proof Γ (.iff (.lt x y) (midpoint x N)) := by
  have h := criterion r.fst f l
  let b := Form.lt x y
  let m := midpoint x N
  have u := (h.fst.more b).mp (increaseHere (r.more b) (Proof.here b Γ))
  have v := applyIncrease ((h.snd.more m).mp (Proof.here m Γ)) (r.more m)
  exact .pair (.intro u) (.intro v)

def fitsAfter (x y : Term n) : Form n :=
  .all (.imp (.lt y.lift (var 0)) (fitsZeroF x.lift (var 0)))

theorem zeroAfter (b : Proof Γ (.lt x y)) : Proof Γ (fitsAfter x y) := by
  let p := Form.lt y.lift (var 0)
  exact .gen (.intro (fitsZero ((shiftLess b).more p) (Proof.here p _)))

def lastTest (x y : Term n) : Form n :=
  .all (.imp (tableOK (Laver.Arith.next x.lift) (var 0))
    (.and (.iff (.lt x.lift y.lift) (midpoint x.lift (var 0)))
      (.imp (midpoint x.lift (var 0)) (fitsAfter x.lift y.lift))))

theorem checkLast (f : Proof Γ (tableOK s M)) (r : Proof Γ (actionF s M (num 1) x y)) :
    Proof Γ (lastTest x y) := by
  let p := tableOK (Laver.Arith.next x.lift) (var 0)
  let m := midpoint x.lift (var 0)
  have t := shiftProof r
  rw [actionLift] at t
  have c := atImage (N := var 0) ((raiseOK f).more p) (t.more p) (Proof.here p _)
  exact .gen (.intro (.pair c (.intro (zeroAfter ((c.snd.more m).mp (.here _ _))))))

def terminal (s M B i : Term n) : Form n :=
  .ex (.ex (.and
    (crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0))
    (lastTest (var 1) (var 0))))

theorem testStep (f : Proof Γ (tableOK s M)) (h : Proof Γ (hop s B s M i)) :
    Proof Γ (terminal s M B i) := by
  let p := destination s.lift B.lift s.lift M.lift i.lift (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift i.lift.lift (var 1) (var 0)
  apply withWitness (p := p) h
  apply withWitness (p := q) (Proof.here p (raiseCtx Γ))
  have c := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have d := ((raiseOK ((raiseOK f).more p)).more q)
  exact .pair c (checkLast (x := var 1) (y := var 0) d c.snd.snd)

def lastAt (k s M : Term n) : Form n :=
  .and (tableOK s M) (.ex (.and (anchored k.lift s.lift M.lift (var 0))
    (terminal s.lift M.lift (var 0) (penultimate k.lift))))

theorem lastOpen (k s M : Term n) :
    Proof [] (.imp (anchoredAt k s M) (lastAt k s M)) := by
  let p := anchored k.lift s.lift M.lift (var 0)
  have h := Proof.here (anchoredAt k s M) []
  have c := Proof.here p (raiseCtx [anchoredAt k s M])
  have u := testStep (B := var 0) (i := penultimate k.lift)
    ((raiseOK h.fst).more p) c.fst.snd.snd.snd
  exact .intro (.pair h.fst (withWitness h.snd (.pair c u)))

def lastSentence : Form 0 :=
  .imp ltSentence (.all (.ex (.ex (lastAt (var 2) (var 1) (var 0)))))

theorem lastProof : PA lastSentence := by
  apply Proof.intro
  apply Proof.gen
  have h := ((anchoredProof.more ltSentence).mp (.here _ _)).fresh
  exact (mapEx (mapEx (lastOpen (var 2) (var 1) (var 0) (n := 3)))).closed.mp h

end LTF.D.Internal.Exact
