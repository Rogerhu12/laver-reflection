import LTF.D.Divisibility

/-! Uniqueness of Euclidean quotient and remainder in the PA calculus. -/
namespace LTF.D.Internal

open Laver.Arith
open Laver.Arith.Term (var num add mul)

variable {n : Nat} {Γ : Context n} {x y : Term n}

theorem shiftProof {p : Form n} (h : Proof Γ p) : Proof (raiseCtx Γ) p.lift :=
  (Supply.vacuous h).fresh

theorem shiftLess (h : Proof Γ (.lt x y)) : Proof (raiseCtx Γ) (.lt x.lift y.lift) := by
  have e := shiftProof h
  simp only [Form.lift, Form.sub, shiftEq] at e
  exact e

theorem shiftEqual (h : Proof Γ (.eq x y)) : Proof (raiseCtx Γ) (.eq x.lift y.lift) := by
  have e := shiftProof h
  simp only [Form.lift, Form.sub, shiftEq] at e
  exact e

theorem sameFromGaps (x y u v : Term n)
    (hu : Proof Γ (.eq y (add x u))) (hv : Proof Γ (.eq x (add y v))) :
    Proof Γ (.eq x y) := by
  have h := tr hv (tr (addR v hu) (assoc x u v))
  have q := tr (addSwap (add u v) x) (tr (sym h) (sym (zeroPlus x)))
  have a := (cancelSum (add u v) (num 0) x).mp q
  have b := (zeroSummand u v).mp a
  exact sym (tr hu (tr (addL x b) (.base (.add0 x))))

theorem antisymmGap (x y : Term n)
    (h : Proof Γ (.neg (.lt x y))) (k : Proof Γ (.neg (.lt y x))) :
    Proof Γ (.eq x y) := by
  have a := (gapOfNot x y).closed.mp k
  have b := (gapOfNot y x).closed.mp h
  apply Proof.exE a
  have e : Proof (raiseCtx Γ) (gapF y.lift x.lift) := by
    have t := shiftProof b
    simp only [gapF, Form.lift, Form.sub, Form.ex, shiftEq, Term.sub, upTerm] at t
    exact t
  let p := Form.eq y.lift (add x.lift (var 0))
  have first := shiftEqual (Proof.here p (raiseCtx Γ))
  apply Proof.exE (e.more p)
  simp only [Form.lift, Form.sub, shiftEq]
  exact sameFromGaps x.lift.lift y.lift.lift (var 1) (var 0) (first.more _) (.here _ _)

/-- A larger quotient forces the old remainder to reach the divisor. -/
theorem remainderGap (d r s q v w : Term n)
    (e : Proof Γ (.eq (add r (mul d q)) (add s (mul d v))))
    (hv : Proof Γ (.eq v (add q (Laver.Arith.next w)))) :
    Proof Γ (.neg (.lt r d)) := by
  have split := tr (mulL d hv)
    (tr (mulAdd d q (Laver.Arith.next w)) (addSwap (mul d q) (mul d (Laver.Arith.next w))))
  have h := tr e (tr (addL s split) (sym (assoc s (mul d (Laver.Arith.next w)) (mul d q))))
  have a := (cancelSum r (add s (mul d (Laver.Arith.next w))) (mul d q)).mp h
  have b := tr a (tr (addL s (.base (.mulS d w))) (sym (assoc s (mul d w) d)))
  exact .negI (leftLt (sym (b.more _)) (.here _ _)) (addNotLt _ _)

theorem quotientNotLess (d r s q v : Term n) (hr : Proof Γ (.lt r d))
    (e : Proof Γ (.eq (add r (mul d q)) (add s (mul d v)))) :
    Proof Γ (.neg (.lt q v)) := by
  let w := Form.eq v.lift (add q.lift (Laver.Arith.next (var 0)))
  have bad : Proof Γ (.all (.neg w)) := by
    apply Proof.gen
    apply Proof.negI (q := .lt r.lift d.lift)
    · exact (shiftLess hr).more _
    · exact remainderGap d.lift r.lift s.lift q.lift v.lift (var 0)
        ((shiftEqual e).more _) (.here _ _)
  exact .negI (bad.more _) (.mp (.fst (.base (.ldef q v))) (.here _ _))

theorem divisionUnique (d r s q v : Term n) (hr : Proof Γ (.lt r d))
    (hs : Proof Γ (.lt s d))
    (e : Proof Γ (.eq (add r (mul d q)) (add s (mul d v)))) :
    Proof Γ (.and (.eq q v) (.eq r s)) := by
  have eq := antisymmGap q v (quotientNotLess d r s q v hr e)
    (quotientNotLess d s r v q hs (sym e))
  have same := tr e (sym (addL s (mulL d eq)))
  exact .pair eq ((cancelSum r s (mul d q)).mp same)

end LTF.D.Internal
