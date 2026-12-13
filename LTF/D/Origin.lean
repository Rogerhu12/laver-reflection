import LTF.D.ExactValue
import LTF.D.FromEdges

/-! Compute the first positive coordinate from the recursor, including
the wrap case at modulus two. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Step (C firstAt moveColumn moveEntry)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Block (readLift readSub)
open LTF.D.Internal.Path (crossing destination walk transitionAt raiseOK)
open LTF.D.Internal.Coordinates (actCongr reindex)

variable {n : Nat} {Γ : Context n} {s M B H x y i : Term n}

theorem powOne : Proof Γ (.eq (two (num 1)) (Laver.Arith.next (num 1))) := by
  have e : Proof Γ (.eq (two (num 1)) (two (Laver.Arith.next (num 0)))) :=
    twoEq (.base (.numeral 0))
  exact tr e (tr (.base (.powS (num 2) (num 0)))
    (tr (mulR (num 2) (.base (.pow0 (num 2))))
      (tr (mulOneLeft (num 2)) (.base (.numeral 1)))))

theorem firstInside (f : Proof Γ (tableOK s M))
    (h : Proof Γ (actionF s M (num 1) (num 0) y)) :
    Proof Γ (.lt (Laver.Arith.next (num 1)) (two s)) := by
  let b := Form.lt (Laver.Arith.next (num 1)) (two s)
  have e := antisymmGap (Laver.Arith.next (num 1)) (two s)
    (Proof.here (.neg b) Γ) ((noReverseSucc f.snd.fst).more _)
  have r := (firstAt (two s) M (num 1) f.snd.snd.snd f.snd.fst).snd
  have c := moveColumn ((r.more (.neg b)).mp e)
    (sym (.base (.pow0 (num 2))))
  have bad := nonzero (readValue (h.more (.neg b)) c)
  exact .reductio (.refl (num 0)) bad

theorem firstImage (f : Proof Γ (tableOK s M))
    (h : Proof Γ (actionF s M (num 1) (num 0) y)) : Proof Γ (.eq y (num 1)) := by
  have r := (firstAt (two s) M (num 1) f.snd.snd.snd f.snd.fst).fst.mp (firstInside f h)
  have c : Proof Γ (C (two s) M (num 1) (two (num 0)) (two (num 1))) :=
    moveEntry (moveColumn r (sym (.base (.pow0 (num 2))))) (sym powOne)
  exact power (readValue h c)

theorem readEqual (r : Proof Γ (readF s B i x)) (e : Proof Γ (.eq x y)) :
    Proof Γ (readF s B i y) := by
  have k := Proof.replace (readF s.lift B.lift i.lift (var 0)) e
  simp only [Form.inst, readSub, Term.sub, unplug] at k
  exact k r

theorem firstCrossing (f : Proof Γ (tableOK s M))
    (r : Proof Γ (readF s B (num 0) (num 0)))
    (c : Proof Γ (crossing s B s M (num 0) x y)) :
    Proof Γ (readF s B (num 1) (num 1)) := by
  have e := functionalRead _ _ _ _ _ c.fst r
  have k := actCongr c.snd.snd e (.refl y)
  have t := readEqual c.snd.fst (firstImage f k)
  exact reindex t (sym (.base (.numeral 0)))

theorem firstRead (f : Proof Γ (tableOK s M))
    (w : Proof Γ (walk s B s M H)) (hi : Proof Γ (.lt (num 0) H)) :
    Proof Γ (readF s B (num 1) (num 1)) := by
  let p := destination s.lift B.lift s.lift M.lift (num 0) (var 0)
  let q := crossing s.lift.lift B.lift.lift s.lift.lift M.lift.lift (num 0) (var 1) (var 0)
  apply Proof.exE (p := p) (transitionAt w hi)
  rw [readLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [readLift]
  exact firstCrossing (x := var 1) (y := var 0)
    ((raiseOK ((raiseOK f).more p)).more q)
    ((shiftRead ((shiftRead w.fst).more p)).more q) (.here q _)

def originRule (H s M B : Term n) : Form n :=
  .imp (tableOK s M) (.imp (Supply.orbit H s M B)
    (.imp (.lt (num 0) H) (readF s B (num 1) (num 1))))

theorem originOpen (H s M B : Term n) : Proof [] (originRule H s M B) := by
  let f := tableOK s M
  let w := walk s B s M H
  let p := Form.lt (num 0) H
  exact .intro (.intro (.intro (firstRead (((Proof.here f []).more w).more p)
    ((Proof.here w [f]).more p) (.here _ _))))

def originSentence : Form 0 :=
  close (originRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem originProof : PA originSentence :=
  closeProof (n := 4) (originOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Exact
