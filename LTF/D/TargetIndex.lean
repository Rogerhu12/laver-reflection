import LTF.D.LadderSpan

/-! Rung j encodes C_(1+j), so the target at time i uses rung
8+4*i. A track of length len includes time len. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)

variable {n m : Nat} {Γ : Context n} {K H len i j : Term n}

def four (n : Nat) : Term n := tick 4 (num 0)
def targetIndex (i : Term n) := add (tick 8 (num 0)) (mul (four n) i)

theorem fourSub (σ : Laver.Arith.Sub n m) : (four n).sub σ = four m := by
  simp only [four, tickSub, Term.sub]

theorem targetIndexSub (i : Term n) (σ : Laver.Arith.Sub n m) :
    (targetIndex i).sub σ = targetIndex (i.sub σ) := by
  simp only [targetIndex, Term.sub, tickSub, fourSub]

theorem targetZero : Proof Γ (.eq (targetIndex (num 0)) (tick 8 (num 0))) :=
  tr (addL (tick 8 (num 0)) (.base (.mul0 (four n)))) (.base (.add0 _))

theorem targetStep (i : Term n) :
    Proof Γ (.eq (targetIndex (Laver.Arith.next i)) (tick 4 (targetIndex i))) :=
  tr (addL (tick 8 (num 0)) (.base (.mulS (four n) i)))
    (tr (sym (assoc _ _ _)) (tickPlus 4 (targetIndex i)))

theorem coveredSum (r : Proof Γ (covered K H (add i j))) : Proof Γ (covered K H i) :=
  Step.tailLess (leftLt (tr (addSwap (offset H j) (point H i H))
    (sym (pointSum H i j H))) r)

theorem targetAdd (i j : Term n) :
    Proof Γ (.eq (targetIndex (add i j)) (add (targetIndex i) (mul (four n) j))) :=
  tr (addL (tick 8 (num 0)) (mulAdd (four n) i j)) (sym (assoc _ _ _))

theorem targetRoom (r : Proof Γ (covered K H (targetIndex len)))
    (h : Proof Γ (.lt i (Laver.Arith.next len))) :
    Proof Γ (covered K H (targetIndex i)) := by
  let p := Form.eq len.lift (add i.lift (var 0))
  apply Proof.exE (p := p) ((gapOfNot i len).closed.mp (notBack h))
  simp only [Form.lift, coveredSub, targetIndexSub, shiftEq]
  have e := tr (addL (tick 8 (num 0)) (mulL (four (n+1)) (Proof.here p (raiseCtx Γ))))
    (targetAdd i.lift (var 0))
  exact coveredSum (coveredChange e ((raiseCovered r).more p))

theorem initialRoom (r : Proof Γ (covered K H (targetIndex len))) :
    Proof Γ (covered K H (tick 8 (num 0))) :=
  coveredChange targetZero (targetRoom r (zeroBound len))

end LTF.D.Internal.Exact
