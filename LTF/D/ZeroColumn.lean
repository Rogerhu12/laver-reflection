import LTF.D.TableRise

/-! The column indexed by zero is constant. If x = a*0 were nonzero,
then a < x, so a+1 is in range and x*(a+1) = a+1 contradicts rise. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n : Nat} {Γ : Context n} {d M a b x u : Term n}

theorem findEntry (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (hb : Proof Γ (.lt b d)) :
    Proof Γ (found d M a b) := by
  have k := specializeBelow (allRows h hd) ha
  simp only [Form.inst, goodRowSub, Term.sub, unplug] at k
  exact rowAt k hb

theorem identifyRight (h : Proof Γ (commonValue d M a x u b))
    (k : Proof Γ (C d M a b u)) : Proof Γ (C d M x u u) := by
  let p := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift a.lift b.lift (var 0)) (C d.lift M.lift x.lift u.lift (var 0)))
  apply Proof.exE (p := p) h
  have w := Proof.here p (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift a.lift b.lift (var 0) u.lift).closed.mp
    w.snd.fst).mp ((raiseEntry k).more p)
  rw [entryLift]
  exact moveEntry w.snd.snd e

theorem zeroFix (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (c : Proof Γ (C d M a (num 0) x))
    (k : Proof Γ (C d M a (num 1) u)) : Proof Γ (C d M x u u) := by
  have f := (dynamicStep d M a (num 0) x u (num 1)).closed.mp h
  have g := (f.mp (.pair ha (.pair (zeroInside hd) hd))).mp
    (.pair (zeroOne h hd) (.pair c k))
  exact identifyRight g k

theorem nextInside (ax : Proof Γ (.lt a x)) (hx : Proof Γ (.lt x d)) :
    Proof Γ (.lt (Laver.Arith.next a) d) := by
  have le := (gapOfNot (Laver.Arith.next a) x).closed.mp (noReverseSucc ax)
  exact ((gapLeft (Laver.Arith.next a) x d).closed.mp le).mp hx

theorem noHigherZero (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) (cx : Proof Γ (datum d M a (num 0) x)) :
    Proof Γ (.eq x (num 0)) := by
  let ne := Form.neg (.eq x (num 0))
  have ax := (cx.snd.snd.more ne).mp (.here _ _)
  have hu := nextInside ax (cx.fst.more ne)
  have k := ((firstAt d M a h ha).fst.more ne).mp hu
  have e := zeroFix (h.more ne) (hd.more ne) (ha.more ne) (cx.snd.fst.more ne) k
  have r := tableRise (h.more ne) (hd.more ne) (cx.fst.more ne) hu e
  exact .reductio (r.mp (.base (.nz a))) (noReverseSucc ax)

theorem zeroColumn (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (ha : Proof Γ (.lt a d)) : Proof Γ (C d M a (num 0) (num 0)) := by
  let p := datum d.lift M.lift a.lift (num 0) (var 0)
  apply Proof.exE (p := p) (findEntry h hd ha (zeroInside hd))
  rw [entryLift]
  have k := Proof.here p (raiseCtx Γ)
  exact moveEntry k.snd.fst (noHigherZero ((validLift h).more p) ((shiftLess hd).more p)
    ((shiftLess ha).more p) k)

def zeroColumnSentence : Form 0 :=
  close (Form.imp (valid (var 2) (var 1)) (.imp (.lt (num 1) (var 2))
    (.imp (.lt (var 0) (var 2)) (C (var 2) (var 1) (var 0) (num 0) (num 0)))) : Form 3)

theorem zeroColumnProof : PA zeroColumnSentence := by
  let f := valid (var 2 : Term 3) (var 1)
  let b := Form.lt (num 1 : Term 3) (var 2)
  let a := Form.lt (var 0 : Term 3) (var 2)
  exact closeProof (n := 3) (.intro (.intro (.intro (zeroColumn
    (((Proof.here f []).more b).more a) ((Proof.here b [f]).more a) (.here _ _)))))

end LTF.D.Internal.Step
