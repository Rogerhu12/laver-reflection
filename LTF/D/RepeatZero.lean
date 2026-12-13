import LTF.D.Complement
import LTF.D.ZeroArithmetic

/-! Two equal readings separated by p force the row to vanish at p.
Advance both columns until the larger column wraps to zero. The
unwrapped successor then has complement p. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add)

variable {n m : Nat} {Γ : Context n} {d M a p i : Term n}

def gapTest (d M a p i : Term n) : Form n :=
  .imp (.lt (add p i) d) (.imp (repeatAt d M a i (add p i)) (C d M a p (num 0)))

theorem gapTestSub (d M a p i : Term n) (σ : Laver.Arith.Sub n m) :
    (gapTest d M a p i).sub σ =
      gapTest (d.sub σ) (M.sub σ) (a.sub σ) (p.sub σ) (i.sub σ) := by
  simp only [gapTest, Form.sub, repeatSub, entrySub, Term.sub]

theorem zeroAtWrap (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt (num 0) p))
    (h : Proof Γ (.lt (add p i) d)) (r : Proof Γ (repeatAt d M a i (add p i)))
    (e : Proof Γ (.eq (Laver.Arith.next (add p i)) d)) : Proof Γ (C d M a p (num 0)) := by
  have sum := tr (.base (.addS p i)) e
  have hi := complementBound hp sum
  have b := tailLess h
  have left := (firstAt d M i f.fst b).fst.mp hi
  have right := (firstAt d M (add p i) f.fst h).snd.mp e
  have step := successorOfRepeat f h b (reverseRepeat r) right left
  have z := repeatRead step (zeroColumn f.fst f.snd.fst f.snd.snd)
  exact complementZero f (positiveSucc i) hp (tr (addSwap (Laver.Arith.next i) p) sum) z

def laterGaps (d M a p i : Term n) :=
  above d i (gapTest d.lift M.lift a.lift p.lift (var 0))

theorem useNextGap (ih : Proof Γ (laterGaps d M a p i))
    (h : Proof Γ (.lt (add p (Laver.Arith.next i)) d)) :
    Proof Γ (gapTest d M a p (Laver.Arith.next i)) := by
  have k := specializeBelow ih (tailLess h)
  simp only [Form.inst, Form.sub, gapTestSub, Term.sub, unplug] at k
  exact k.mp (selfNext i)

theorem reduceGap (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt (num 0) p))
    (ih : Proof Γ (laterGaps d M a p i)) (h : Proof Γ (.lt (add p i) d))
    (r : Proof Γ (repeatAt d M a i (add p i))) : Proof Γ (C d M a p (num 0)) := by
  let b := Form.lt (Laver.Arith.next (add p i)) d
  apply byCases b (.neg b) _ (.intro (.here _ _))
  · have k := leftLt (.base (.addS p i)) (Proof.here b Γ)
    have t := shiftStep (f.more b) k (r.more b)
    exact .intro (((useNextGap (ih.more b) k).mp k).mp t)
  · have e := antisymmGap (Laver.Arith.next (add p i)) d (Proof.here (.neg b) Γ)
      ((noReverseSucc h).more _)
    exact .intro (zeroAtWrap (f.more _) (hp.more _) (h.more _) (r.more _) e)

theorem allGaps (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt (num 0) p)) :
    Proof Γ (below d (gapTest d.lift M.lift a.lift p.lift (var 0))) := by
  apply downward d (gapTest d.lift M.lift a.lift p.lift (var 0))
  have e : insertAfter (gapTest d.lift M.lift a.lift p.lift (var 0)) =
      gapTest d.lift.lift M.lift.lift a.lift.lift p.lift.lift (var 0) := by
    simp only [insertAfter, gapTestSub, Term.sub, upTerm, shiftEq] <;> rfl
  unfold descentStep
  rw [e]
  let b := Form.lt (var 0) d.lift
  let ih := laterGaps d.lift M.lift a.lift p.lift (var 0)
  let h := Form.lt (add p.lift (var 0)) d.lift
  let r := repeatAt d.lift M.lift a.lift (var 0) (add p.lift (var 0))
  have g := ((((shiftActive f).more b).more ih).more h).more r
  have t := ((((shiftLess hp).more b).more ih).more h).more r
  have u := ((Proof.here ih (b :: raiseCtx Γ)).more h).more r
  exact .intro (.intro (.intro (.intro (reduceGap g t u ((Proof.here h _).more r) (.here r _)))))

theorem zeroOfRepeatGap (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt (num 0) p))
    (h : Proof Γ (.lt (add p i) d)) (r : Proof Γ (repeatAt d M a i (add p i))) :
    Proof Γ (C d M a p (num 0)) := by
  have k := specializeBelow (allGaps f hp) (tailLess h)
  simp only [Form.inst, gapTestSub, Term.sub, unplug] at k
  exact (k.mp h).mp r

theorem zeroOfDoubleRepeat (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt (num 0) p))
    (h : Proof Γ (.lt (add p p) d)) (r : Proof Γ (repeatAt d M a p (add p p))) :
    Proof Γ (C d M a p (num 0)) :=
  zeroOfRepeatGap f hp h r

end LTF.D.Internal.Step
