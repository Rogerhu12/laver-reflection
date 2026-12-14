import LTF.D.ActionCut

/-! In PA, the zeros of a row inside the table are precisely the
multiples of its first positive zero, when such a zero has been given. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var add mul)

variable {n : Nat} {Γ : Context n} {d M a p x i r q : Term n}

def multipleTest (d M a p : Term n) : Form (n+1) :=
  let j := mul p.lift (var 0)
  .imp (.lt j d.lift) (C d.lift M.lift a.lift j (num 0))

theorem zeroAtNextMultiple (f : Proof Γ (active d M a)) (z : Proof Γ (C d M a p (num 0)))
    (ih : Proof Γ (.imp (.lt (mul p i) d) (C d M a (mul p i) (num 0))))
    (b : Proof Γ (.lt (mul p (Laver.Arith.next i)) d)) :
    Proof Γ (C d M a (mul p (Laver.Arith.next i)) (num 0)) := by
  have e := tr (Γ := Γ) (addSwap p (mul p i)) (sym (.base (.mulS p i)))
  have lt := leftLt e b
  exact moveColumn (shiftValue f z lt (ih.mp (tailLess lt))) e

/-- The induction variable is the quotient. Its product is tested for
membership in the table before any shift is applied. -/
theorem allMultiples (f : Proof Γ (active d M a))
    (w : Proof Γ (.and (.lt p d) (C d M a p (num 0)))) :
    Proof Γ (.all (multipleTest d M a p)) := by
  let t := multipleTest d M a p
  refine .mp (.mp (.base (.induction t)) ?_) (.gen (.intro ?_))
  · simp only [t, multipleTest, Form.inst, Form.sub, entrySub, Term.sub, unplug]
    have z := zeroColumn f.fst f.snd.fst f.snd.snd
    exact .intro ((moveColumn z (sym (.base (.mul0 p)))).more _)
  · let b := Form.lt (mul p.lift (Laver.Arith.next (var 0))) d.lift
    simp only [t, multipleTest, Form.sub, entrySub, Term.sub, skeep]
    exact .intro (zeroAtNextMultiple (i := var 0) (((shiftActive f).more t).more b)
      (((raiseEntry w.snd).more t).more b) ((Proof.here t (raiseCtx Γ)).more b) (.here _ _))

theorem multipleZero (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt p d))
    (z : Proof Γ (C d M a p (num 0))) (b : Proof Γ (.lt x d))
    (v : Proof Γ (dividesF p x)) : Proof Γ (C d M a x (num 0)) := by
  let e := Form.eq x.lift (mul p.lift (var 0))
  apply Proof.exE (p := e) v
  rw [entryLift]
  have k := (allMultiples f (.pair hp z)).fresh.more e
  have h := sym (Proof.here e (raiseCtx Γ))
  exact moveColumn (k.mp (leftLt h ((shiftLess b).more e))) h

/-- Read a repeated entry in the other direction using uniqueness at
the translated address. -/
theorem zeroBeforeShift (f : Proof Γ (active d M a)) (z : Proof Γ (C d M a p (num 0)))
    (b : Proof Γ (.lt (add p r) d)) (u : Proof Γ (C d M a (add p r) (num 0))) :
    Proof Γ (C d M a r (num 0)) := by
  have k := (shiftAll f z).spec r
  simp only [shifted, Form.inst, Form.sub, repeatSub, Term.sub, unplug] at k
  let t := Form.and (C d.lift M.lift a.lift r.lift (var 0))
    (C d.lift M.lift a.lift (add p r).lift (var 0))
  apply Proof.exE (p := t) (k.mp b)
  rw [entryLift]
  have y := Proof.here t (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift a.lift (add p r).lift (var 0) (num 0)).closed.mp
    y.snd).mp ((raiseEntry u).more t)
  exact moveEntry y.fst e

theorem zeroRemainder (f : Proof Γ (active d M a)) (hp : Proof Γ (.lt p d))
    (z : Proof Γ (C d M a p (num 0))) (b : Proof Γ (.lt x d))
    (zx : Proof Γ (C d M a x (num 0))) (v : Proof Γ (residue p x r)) :
    Proof Γ (C d M a r (num 0)) := by
  let t := Form.eq x.lift (add r.lift (mul p.lift (var 0)))
  apply Proof.exE (p := t) v
  rw [entryLift]
  have e := Proof.here t (raiseCtx Γ)
  have g := (shiftActive f).more t
  have l := (shiftLess b).more t
  have small := tailLess (leftLt (sym e) l)
  have m := multipleZero g ((shiftLess hp).more t) ((raiseEntry z).more t)
    small (divIntro (var 0) (.refl _))
  have eq := tr e (addSwap r.lift (mul p.lift (var 0)))
  exact zeroBeforeShift g m (leftLt (sym eq) l) (moveColumn ((raiseEntry zx).more t) eq)

def noEarlierZero (d M a p : Term n) :=
  below p (.imp (.lt (num 0) (var 0)) (.neg (C d.lift M.lift a.lift (var 0) (num 0))))

theorem raiseNoEarlier (h : Proof Γ (noEarlierZero d M a p)) :
    Proof (raiseCtx Γ) (noEarlierZero d.lift M.lift a.lift p.lift) := by
  have u := shiftProof h
  simp only [noEarlierZero, below, Form.lift, Form.sub, entrySub, Term.sub, upTerm, shiftEq] at u
  exact u

theorem smallZeroEq (h : Proof Γ (noEarlierZero d M a p)) (lt : Proof Γ (.lt r p))
    (z : Proof Γ (C d M a r (num 0))) : Proof Γ (.eq r (num 0)) := by
  have u := specializeBelow h lt
  simp only [Form.inst, Form.sub, entrySub, Term.sub, unplug] at u
  exact antisymmGap r (num 0) (notLtZero r) (.negI (z.more _) ((u.more _).mp (.here _ _)))

theorem dividesOfZero (f : Proof Γ (active d M a)) (pos : Proof Γ (.lt (num 0) p))
    (hp : Proof Γ (.lt p d)) (z : Proof Γ (C d M a p (num 0)))
    (min : Proof Γ (below p (.imp (.lt (num 0) (var 0))
      (.neg (C d.lift M.lift a.lift (var 0) (num 0))))))
    (b : Proof Γ (.lt x d)) (zx : Proof Γ (C d M a x (num 0))) :
    Proof Γ (dividesF p x) := by
  let t := Form.and (.lt (var 0) p.lift) (residue p.lift x.lift (var 0))
  apply Proof.exE (p := t) (Exact.representative pos x)
  rw [divLift]
  have h := Proof.here t (raiseCtx Γ)
  have zr := zeroRemainder ((shiftActive f).more t) ((shiftLess hp).more t)
    ((raiseEntry z).more t) ((shiftLess b).more t) ((raiseEntry zx).more t) h.snd
  have e := smallZeroEq ((raiseNoEarlier min).more t) h.fst zr
  exact Projection.multipleOfZero (smallCongr h.snd e)

theorem zeroIffMultiple (f : Proof Γ (active d M a)) (pos : Proof Γ (.lt (num 0) p))
    (hp : Proof Γ (.lt p d)) (z : Proof Γ (C d M a p (num 0)))
    (min : Proof Γ (noEarlierZero d M a p)) (b : Proof Γ (.lt x d)) :
    Proof Γ (.iff (C d M a x (num 0)) (dividesF p x)) :=
  .pair (.intro (dividesOfZero (f.more _) (pos.more _) (hp.more _) (z.more _)
    (min.more _) (b.more _) (.here _ _)))
    (.intro (multipleZero (f.more _) (hp.more _) (z.more _) (b.more _) (.here _ _)))

end LTF.D.Internal.Step
