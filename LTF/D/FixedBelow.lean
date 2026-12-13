import LTF.D.ActionCut

/-! A cut for a row in the internal action graph. The interval of
fixed inputs includes a realization for each such input. At the cut
we assert strict motion only for realized, unsaturated outputs. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var)
open LTF.D.Internal.Supply (tableOK)

variable {n : Nat} {Γ : Context n} {s M a x y : Term n}

theorem fixedBelow (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.neg (.lt s x)))
    (v : Proof Γ (dividesF (two x) a)) : Proof Γ (fixesF s M a x) := by
  let p := Form.lt (var 0) x.lift
  have h := Proof.here p (raiseCtx Γ)
  have j := shiftProof hx
  simp only [Form.lift, Form.sub, shiftEq] at j
  have b := ltOfNotGt h (j.more p)
  have d := lowerPower ((Step.raiseDvd v).more p) (noReverseSucc h)
  have k := byRow ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftLess ha).more p) b
  exact .gen (.intro (k.fst.mp d))

theorem fixedDivisor (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (r : Proof Γ (actionF s M a x x)) :
    Proof Γ (dividesF (two (Laver.Arith.next x)) a) := by
  have k := (byRow levels f ha r.fst).snd
  let p := Form.neg (dividesF (two (Laver.Arith.next x)) a)
  exact .reductio (applyIncrease ((k.more p).mp (.here _ _)) (r.more p)) (noSelf _)

theorem nondecreasing (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (r : Proof Γ (actionF s M a x y)) :
    Proof Γ (.neg (.lt y x)) := by
  have k := byRow levels f ha r.fst
  let p := Form.lt y x
  let v := dividesF (two (Laver.Arith.next x)) a
  have e := single ((r.more p).more v) (((k.fst.more p).more v).mp (.here _ _))
  have j := leftLt (sym e) ((Proof.here p Γ).more v)
  have t := applyIncrease ((k.snd.more p).mp (.negI j (noSelf _))) (r.more p)
  exact .negI t (noReverse (.here _ _))

theorem atCritical (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (v : Proof Γ (valueF s x a)) :
    Proof Γ (.and (fixesF s M a x) (increases s M a x)) :=
  .pair (fixedBelow levels f ha (noReverse v.fst) v.snd.fst)
    ((byRow levels f ha v.fst).snd.mp v.snd.snd)

def cutAt (s M a x : Term n) : Form n :=
  .imp (tableOK s M) (.imp (.lt a (two s)) (.imp (valueF s x a)
    (.and (fixesF s M a x) (increases s M a x))))

theorem cutAtOpen (u : Proof Γ (allLevels n)) (s M a x : Term n) :
    Proof Γ (cutAt s M a x) := by
  let f := tableOK s M
  let b := Form.lt a (two s)
  let v := valueF s x a
  exact .intro (.intro (.intro (atCritical (((u.more f).more b).more v)
    (((Proof.here f Γ).more b).more v) ((Proof.here b _).more v) (Proof.here v _))))

def criticalSentence : Form 0 :=
  .imp ltSentence (.all (.all (.all (.all (cutAt (var 3) (var 2) (var 1) (var 0))))))

theorem criticalProof : PA criticalSentence := by
  apply Proof.intro
  have u := (levelsProof.more ltSentence).mp (.here _ _)
  have r := raiseLevels (raiseLevels (raiseLevels (raiseLevels u)))
  exact .gen (.gen (.gen (.gen (cutAtOpen r (var 3) (var 2) (var 1) (var 0)))))

end LTF.D.Internal.Exact
