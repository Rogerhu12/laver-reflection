import LTF.D.BlockOrder
import LTF.D.Digits

/-! Construct and extend a digit block in PA. The upper quotient in
digitF has to be smaller than the successor of the code. -/
namespace LTF.D.Internal.Block

open Laver.Arith
open Laver.Arith.Term (num var add mul pow)
variable {n m : Nat} {Γ : Context n} {d i x z r q a y : Term n}

def append (d z i y : Term n) := add z (mul (pow d i) y)

theorem divisionSub (d z q : Term n) (σ : Laver.Arith.Sub n m) :
    (divisionF d z q).sub σ = divisionF (d.sub σ) (z.sub σ) (q.sub σ) := by
  simp only [divisionF, Form.ex, Form.and, Form.sub, Term.sub, upTerm] <;> rfl

theorem readSub (d z i x : Term n) (σ : Laver.Arith.Sub n m) :
    (readF d z i x).sub σ = readF (d.sub σ) (z.sub σ) (i.sub σ) (x.sub σ) := by
  rw [digitSplit, digitSplit]
  simp only [digitBody, Form.and, Form.ex, Form.sub, divisionSub, Term.sub,
    upTerm, Laver.Arith.next, Term.lift] <;> rfl

theorem readLift (d z i x : Term n) :
    (readF d z i x).lift = readF d.lift z.lift i.lift x.lift := by
  simp only [Form.lift, readSub, shiftEq]

theorem putDivision (h : Proof Γ (.lt r d)) (e : Proof Γ (.eq z (add r (mul d q)))) :
    Proof Γ (divisionF d z q) := by
  apply Proof.exI r
  simp only [Form.inst, Form.and, Form.sub, Term.sub, unplug]
  exact .pair h e

theorem quotientBound (h : Proof Γ (.lt (num 0) d))
    (k : Proof Γ (divisionF d z q)) : Proof Γ (.lt q (Laver.Arith.next z)) := by
  let p := Form.and (.lt (var 0) d.lift) (.eq z.lift (add (var 0) (mul d.lift q.lift)))
  apply Proof.exE k
  have e := (Proof.here p (raiseCtx Γ)).snd
  have w := underSum (var 0) (mulBound ((shiftLess h).more p) q.lift)
  simp only [Form.lift, Form.sub, Term.sub, shiftEq, Laver.Arith.next]
  exact rightLt w (addR (num 1) (sym e))

theorem putRead (hd : Proof Γ (.lt (num 0) d)) (hx : Proof Γ (.lt x d))
    (k : Proof Γ (divisionF (pow d i) z (add x (mul d q)))) :
    Proof Γ (readF d z i x) := by
  have low := underSum x (mulBound hd q)
  have hi := quotientBound (posPow hd i) k
  rw [digitSplit]
  refine .pair hx (.exI q ?_)
  simp only [digitBody, Form.and, Form.inst, Form.sub, divisionSub, Term.sub, unplug,
    Laver.Arith.next]
  exact .pair (leTrans low hi) k

theorem readAppended (hd : Proof Γ (.lt (num 0) d))
    (hz : Proof Γ (.lt z (pow d i))) (hy : Proof Γ (.lt y d)) :
    Proof Γ (readF d (append d z i y) i y) := by
  have e : Proof Γ (.eq (add y (mul d (num 0))) y) :=
    tr (addL y (.base (.mul0 d))) (.base (.add0 y))
  exact putRead (q := num 0) hd hy
    (putDivision hz (sym (addL z (mulL (pow d i) e))))

theorem noShrink {a b : Term n} (p : Term n) (h : Proof Γ (gapF a b)) :
    Proof Γ (.neg (.lt (mul p b) (mul p a))) := by
  apply Proof.exE h
  simp only [Form.lift, Form.sub, shiftEq, Term.lift]
  have e := Proof.here (.eq b.lift (add a.lift (var 0))) (raiseCtx Γ)
  have k := tr (mulL p.lift e) (tr (mulAdd _ _ _) (addSwap _ _))
  exact .negI (leftLt (sym (k.more _)) (.here _ _)) (addNotLt _ _)

theorem appendBound
    (hz : Proof Γ (.lt z (pow d i))) (hy : Proof Γ (.lt y d)) :
    Proof Γ (.lt (append d z i y) (pow d (Laver.Arith.next i))) := by
  let p := pow d i
  have h := ltAddR (mul p y) hz
  have e := tr (Γ := Γ) (addSwap p (mul p y)) (sym (.base (.mulS p y)))
  have k := rightLt h e
  have le := noShrink p ((gapOfNot (Laver.Arith.next y) d).closed.mp (noReverseSucc hy))
  exact rightLt (ltOfNotGt k le) (sym (.base (.powS d i)))

end LTF.D.Internal.Block
