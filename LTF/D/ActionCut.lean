import LTF.D.AllLevels

/-! The action of a row fixes all inputs below its valuation and moves
each input at or above that valuation whenever the output is in range.
An entry at a fixed input can also be realized without an action premise. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (tableOK)
open LTF.D.Internal.Step (C residue putResidue sameResidue residueUnique residueOfDvd
  midpointZero identityEntry zeroInside positiveNe)
open LTF.D.Internal.Projection (link project environment powerLt multipleOfZero)
variable {n : Nat} {Γ : Context n} {d s M N r a x y z : Term n}

theorem representative (hd : Proof Γ (.lt (num 0) d)) (a : Term n) :
    Proof Γ (.ex (.and (.lt (var 0) d.lift) (residue d.lift a.lift (var 0)))) := by
  have u := rightLt (Block.afterAdd (mul d a) hd) (sym (.base (.mulS d a)))
  have b := ((ltLast a (mul d a) (mul d (Laver.Arith.next a))).closed.mp
    (Block.mulBound hd a)).mp u
  let p := Form.and (.lt (var 0) (Laver.Arith.next a.lift)) (divisionF d.lift a.lift (var 0))
  let q := Form.and (.lt (var 0) d.lift.lift)
    (.eq a.lift.lift (add (var 0) (mul d.lift.lift (var 1))))
  apply Proof.exE (p := p) (Step.coverRect b)
  have t := Proof.here p (raiseCtx Γ)
  simp only [Form.lift, Form.ex, Form.and, Form.sub, Step.residueSub, Term.sub, upTerm, shiftEq]
  apply Coordinates.withWitness (p := q) t.snd
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact .pair k.fst (putResidue (var 1) k.snd)

theorem residueValue (hx : Proof Γ (.lt x s))
    (r : Proof Γ (residue (two (Laver.Arith.next x)) z (two x))) :
    Proof Γ (valueF s x z) := by
  let p := Form.eq z.lift (add (two x.lift)
    (mul (two (Laver.Arith.next x.lift)) (var 0)))
  have lo : Proof Γ (dividesF (two x) z) := by
    apply Proof.exE (p := p) r
    rw [divLift]
    have k := powerTransfer (Γ := p :: raiseCtx Γ) (Laver.Arith.next x.lift)
      x.lift (two x.lift) (var 0) (num 1) (.refl _)
    exact divCongr (sym (Proof.here p _)) (k.fst.mp (divIntro (num 1) (sym (mulOneRight _))))
  let b := dividesF (two (Laver.Arith.next x)) z
  have d := powerLt (Γ := Γ) (selfNext x)
  have e := residueUnique (d.more b) ((powPos _).more b) (r.more b)
    (residueOfDvd (Proof.here b Γ))
  exact .pair hx (.pair lo (.negI e (positiveNe (powPos _))))

theorem fixedCell (f : Proof Γ (tableOK s M)) (l : Proof Γ (tableOK (Laver.Arith.next x) N))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s))
    (v : Proof Γ (dividesF (two (Laver.Arith.next x)) a))
    (c : Proof Γ (C (two s) M a (two x) z)) : Proof Γ (valueF s x z) := by
  let t := environment (Laver.Arith.next x) s N M
  have h : Proof Γ (link t ⟨num 0,a⟩) :=
    .pair (zeroInside l.snd.fst) (.pair ha (residueOfDvd v))
  have k := identityEntry l.snd.snd.snd l.snd.fst (powerLt (selfNext x))
  exact residueValue hx (project (a := ⟨num 0,a⟩) (atLevels hx f l) h (atPower hx M N) k c)

theorem movedCell (f : Proof Γ (tableOK s M)) (l : Proof Γ (tableOK (Laver.Arith.next x) N))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s))
    (hr : Proof Γ (.lt r (two (Laver.Arith.next x))))
    (rem : Proof Γ (residue (two (Laver.Arith.next x)) a r))
    (pos : Proof Γ (.lt (num 0) r)) : Proof Γ (divisible s M a x) := by
  let t := environment (Laver.Arith.next x) s N M
  have h : Proof Γ (link t ⟨r,a⟩) := .pair hr (.pair ha rem)
  have u := midpointZero x (M := N) (.pair l.snd.snd.snd (.pair l.snd.fst hr)) pos
  exact Projection.highOfLow (a := ⟨r,a⟩) (atLevels hx f l) h (atPower hx M N) u

theorem fixedAction (f : Proof Γ (tableOK s M)) (l : Proof Γ (tableOK (Laver.Arith.next x) N))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s))
    (v : Proof Γ (dividesF (two (Laver.Arith.next x)) a)) :
    Proof Γ (actionF s M a x x) := by
  let p := Step.datum (two s.lift) M.lift a.lift (two x.lift) (var 0)
  have g := Step.findEntry f.snd.snd.snd f.snd.fst ha (powerLt hx)
  have k := Proof.here p (raiseCtx Γ)
  have e := fixedCell ((Path.raiseOK f).more p) ((Path.raiseOK l).more p)
    ((shiftLess ha).more p) ((shiftLess hx).more p) ((Step.raiseDvd v).more p) k.snd.fst
  exact .pair hx (Coordinates.withWitness (p := p) g (.pair k.snd.fst e))

theorem movedAction (f : Proof Γ (tableOK s M)) (l : Proof Γ (tableOK (Laver.Arith.next x) N))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s))
    (v : Proof Γ (.neg (dividesF (two (Laver.Arith.next x)) a))) :
    Proof Γ (increases s M a x) := by
  let d := two (Laver.Arith.next x)
  let p := Form.and (.lt (var 0) d.lift) (residue d.lift a.lift (var 0))
  apply increaseFromCell
  apply Proof.exE (p := p) (representative (powPos (Laver.Arith.next x)) a)
  simp only [Form.lift, divisibleSub, Term.sub, shiftEq]
  have k := Proof.here p (raiseCtx Γ)
  have w := shiftProof v
  change Proof _ (.neg (dividesF d a).lift) at w
  rw [divLift] at w
  let b := Form.neg (.lt (num 0) (var 0 : Term (n+1)))
  have e := antisymmGap (var 0) (num 0) (notLtZero _) (Proof.here b (p :: raiseCtx Γ))
  have t := multipleOfZero (Step.smallCongr (k.snd.more b) e)
  have pos : Proof (p :: raiseCtx Γ) (.lt (num 0) (var 0)) :=
    .reductio t ((w.more p).more b)
  exact movedCell (r := var 0) ((Path.raiseOK f).more p) ((Path.raiseOK l).more p)
    ((shiftLess ha).more p) ((shiftLess hx).more p) k.fst k.snd pos

def behavior (s M a x : Term n) : Form n :=
  let v := dividesF (two (Laver.Arith.next x)) a
  .and (.imp v (actionF s M a x x)) (.imp (.neg v) (increases s M a x))

theorem behaviorSub {m : Nat} (s M a x : Term n) (σ : Laver.Arith.Sub n m) :
    (behavior s M a x).sub σ = behavior (s.sub σ) (M.sub σ) (a.sub σ) (x.sub σ) := by
  simp only [behavior, Form.and, Form.sub, Coordinates.actionSub, increasesSub,
    dividesF, Form.ex, two, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem byRow (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (ha : Proof Γ (.lt a (two s))) (hx : Proof Γ (.lt x s)) : Proof Γ (behavior s M a x) := by
  let l := tableOK (Laver.Arith.next x.lift) (var 0)
  apply Proof.exE (p := l) (levelAt levels x)
  simp only [Form.lift, behaviorSub, shiftEq]
  have k := Proof.here l (raiseCtx Γ)
  have h := (Path.raiseOK f).more l
  have j := (shiftLess ha).more l
  have m := (shiftLess hx).more l
  let v := dividesF (two (Laver.Arith.next x.lift)) a.lift
  exact .pair (.intro (fixedAction (h.more v) (k.more v) (j.more v) (m.more v) (.here _ _)))
    (.intro (movedAction (h.more (.neg v)) (k.more _) (j.more _) (m.more _) (.here _ _)))

def rowCut (s M a x : Term n) : Form n :=
  .imp (tableOK s M) (.imp (.lt a (two s)) (.imp (.lt x s) (behavior s M a x)))

theorem rowCutOpen (u : Proof Γ (allLevels n)) (s M a x : Term n) :
    Proof Γ (rowCut s M a x) := by
  let f := tableOK s M
  let b := Form.lt a (two s)
  let t := Form.lt x s
  exact .intro (.intro (.intro (byRow (((u.more f).more b).more t)
    (((Proof.here f Γ).more b).more t) ((Proof.here b _).more t) (Proof.here t _))))

def rowCutSentence : Form 0 :=
  .imp ltSentence (.all (.all (.all (.all (rowCut (var 3) (var 2) (var 1) (var 0))))))

theorem rowCutProof : PA rowCutSentence := by
  apply Proof.intro
  have u := (levelsProof.more ltSentence).mp (.here _ _)
  have r := raiseLevels (raiseLevels (raiseLevels (raiseLevels u)))
  exact .gen (.gen (.gen (.gen (rowCutOpen r (var 3) (var 2) (var 1) (var 0)))))

end LTF.D.Internal.Exact
