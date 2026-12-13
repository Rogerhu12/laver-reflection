import LTF.D.Repeat

/-! A zero in a row induces a shift on all indices whose translate
is still in range. There is no external sequence of table entries. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)
variable {n : Nat} {Γ : Context n} {d M a b c p i x : Term n}

theorem moveColumn (h : Proof Γ (C d M a b x)) (e : Proof Γ (.eq b c)) :
    Proof Γ (C d M a c x) := by
  have k := Proof.replace (C d.lift M.lift a.lift (var 0) x.lift) e
  simp only [Form.inst, entrySub, Term.sub, unplug] at k
  exact k h

theorem moveRepeated (h : Proof Γ (repeatAt d M a p b)) (e : Proof Γ (.eq b c)) :
    Proof Γ (repeatAt d M a p c) := by
  have k := Proof.replace (repeatAt d.lift M.lift a.lift p.lift (var 0)) e
  simp only [Form.inst, repeatSub, Term.sub, unplug] at k
  exact k h

theorem tailLess (h : Proof Γ (.lt (add p i) d)) : Proof Γ (.lt i d) :=
  ((gapLeft i (add p i) d).closed.mp (giveGap p (addSwap p i))).mp h

theorem shiftStep (f : Proof Γ (active d M a))
    (bound : Proof Γ (.lt (add p (Laver.Arith.next i)) d))
    (ih : Proof Γ (repeatAt d M a i (add p i))) :
    Proof Γ (repeatAt d M a (Laver.Arith.next i) (add p (Laver.Arith.next i))) := by
  have hi := tailLess bound
  have hb := ltTrans (selfNext i) hi
  have h := leftLt (sym (.base (.addS p i))) bound
  have hc := ltTrans (selfNext (add p i)) h
  have l := (firstAt d M i f.fst hb).fst.mp hi
  have r := (firstAt d M (add p i) f.fst hc).fst.mp h
  exact moveRepeated (successorOfRepeat f hb hc ih l r) (sym (.base (.addS p i)))

def shifted (d M a p : Term n) : Form (n+1) :=
  .imp (.lt (add p.lift (var 0)) d.lift)
    (repeatAt d.lift M.lift a.lift (var 0) (add p.lift (var 0)))

theorem shiftAll (f : Proof Γ (active d M a)) (z : Proof Γ (C d M a p (num 0))) :
    Proof Γ (.all (shifted d M a p)) := by
  let r := shifted d M a p
  refine .mp (.mp (.base (.induction r)) ?_) (.gen (.intro ?_))
  · simp only [r, shifted, Form.inst, Form.sub, repeatSub, Term.sub, unplug]
    have e := zeroColumn f.fst f.snd.fst f.snd.snd
    exact .intro ((repeatIntro e (moveColumn z (sym (.base (.add0 p))))).more _)
  · let b := Form.lt (add p.lift (Laver.Arith.next (var 0))) d.lift
    have k := Proof.here b (r :: raiseCtx Γ)
    have lt := leftLt (sym (.base (.addS p.lift (var 0)))) k
    have prev := ((Proof.here r (raiseCtx Γ)).more b).mp (ltTrans (selfNext _) lt)
    simp only [r, shifted, Form.sub, repeatSub, Term.sub, skeep]
    exact .intro (shiftStep (((shiftActive f).more r).more b) k prev)

theorem shiftValue (f : Proof Γ (active d M a)) (z : Proof Γ (C d M a p (num 0)))
    (bound : Proof Γ (.lt (add p i) d)) (v : Proof Γ (C d M a i x)) :
    Proof Γ (C d M a (add p i) x) := by
  have h := (shiftAll f z).spec i
  simp only [shifted, Form.inst, Form.sub, repeatSub, Term.sub, unplug] at h
  exact repeatRead (h.mp bound) v

def shiftRule (d M a p : Term n) : Form n :=
  .imp (active d M a) (.imp (.lt p d) (.imp (C d M a p (num 0)) (.all (shifted d M a p))))

theorem shiftOpen (d M a p : Term n) : Proof [] (shiftRule d M a p) :=
  .intro (.intro (.intro (shiftAll (((Proof.here (active d M a) []).more (.lt p d)).more
    (C d M a p (num 0))) (.here _ _))))

def shiftSentence : Form 0 :=
  close (shiftRule (var 3) (var 2) (var 1) (var 0) : Form 4)

theorem shiftProofPA : PA shiftSentence :=
  closeProof (n := 4) (shiftOpen (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Step
