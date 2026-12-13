import LTF.D.Shift
import LTF.D.BlockOrder

/-! A positive zero of a row gives another zero at the complementary
column. The last simultaneous successor wraps on the translated side. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {d M a p q u : Term n}

theorem complementBound (hp : Proof Γ (.lt (num 0) p))
    (sum : Proof Γ (.eq (add p q) d)) : Proof Γ (.lt q d) :=
  rightLt (Block.afterAdd q hp) (tr (addSwap q p) sum)

theorem reverseRepeat (r : Proof Γ (repeatAt d M a p q)) :
    Proof Γ (repeatAt d M a q p) := by
  let b := Form.and (C d.lift M.lift a.lift p.lift (var 0))
    (C d.lift M.lift a.lift q.lift (var 0))
  apply Proof.exE (p := b) r
  have k := Proof.here b (raiseCtx Γ)
  rw [repeatLift]
  exact repeatIntro k.snd k.fst

theorem complementNext (f : Proof Γ (active d M a))
    (hu : Proof Γ (.lt (Laver.Arith.next u) d))
    (sum : Proof Γ (.eq (add p (Laver.Arith.next u)) d))
    (z : Proof Γ (C d M a p (num 0))) :
    Proof Γ (C d M a (Laver.Arith.next u) (num 0)) := by
  have wrap := tr (sym (.base (.addS p u))) sum
  have b := rightLt (selfNext (add p u)) wrap
  have k := (shiftAll f z).spec u
  simp only [shifted, Form.inst, Form.sub, repeatSub, Term.sub, unplug] at k
  have lo := tailLess b
  have l := (firstAt d M u f.fst lo).fst.mp hu
  have r := (firstAt d M (add p u) f.fst b).snd.mp wrap
  have step := successorOfRepeat f b lo (reverseRepeat (k.mp b)) r l
  exact repeatRead step (zeroColumn f.fst f.snd.fst f.snd.snd)

theorem complementZero (f : Proof Γ (active d M a))
    (hp : Proof Γ (.lt (num 0) p)) (hq : Proof Γ (.lt (num 0) q))
    (sum : Proof Γ (.eq (add p q) d)) (z : Proof Γ (C d M a p (num 0))) :
    Proof Γ (C d M a q (num 0)) := by
  let b := Form.eq q.lift (add (num 0) (Laver.Arith.next (var 0)))
  have bound := complementBound hp sum
  apply Proof.exE (p := b) (Proof.mp (Proof.fst (Proof.base (.ldef (num 0) q))) hq)
  rw [entryLift]
  have e := tr (Proof.here b (raiseCtx Γ)) (zeroPlus (Laver.Arith.next (var 0)))
  have hu := leftLt (sym e) ((shiftLess bound).more b)
  have t := tr (addL p.lift (sym e)) ((shiftEqual sum).more b)
  exact moveColumn (complementNext ((shiftActive f).more b) hu t ((raiseEntry z).more b)) (sym e)

def complementRule (d M a p q : Term n) : Form n :=
  .imp (active d M a) (.imp (.lt (num 0) p) (.imp (.lt (num 0) q)
    (.imp (.eq (add p q) d) (.imp (C d M a p (num 0)) (C d M a q (num 0))))))

theorem complementOpen (d M a p q : Term n) : Proof [] (complementRule d M a p q) := by
  let t := active d M a
  let l := Form.lt (num 0) p
  let r := Form.lt (num 0) q
  let e := Form.eq (add p q) d
  let z := C d M a p (num 0)
  have h := complementZero
    (((((Proof.here t []).more l).more r).more e).more z)
    ((((Proof.here l [t]).more r).more e).more z)
    (((Proof.here r [l,t]).more e).more z)
    ((Proof.here e [r,l,t]).more z)
    (Proof.here z [e,r,l,t])
  exact .intro (.intro (.intro (.intro (.intro h))))

def complementSentence : Form 0 :=
  close (complementRule (var 4) (var 3) (var 2) (var 1) (var 0) : Form 5)

theorem complementProof : PA complementSentence :=
  closeProof (n := 5) (complementOpen (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Step
