import LTF.D.ValueDifference
import LTF.D.ValueZeros
import LTF.D.RepeatZero

/-! In any active row, distinct in-range powers of two cannot give
the same nonzero entry. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (add num var)
variable {n : Nat} {Γ : Context n} {s M a x w z p : Term n}

private theorem zeroFromPowerGap (f : Proof Γ (active (two s) M a))
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w s))
    (c : Proof Γ (C (two s) M a (two x) z)) (l : Proof Γ (C (two s) M a (two w) z))
    (hp : Proof Γ (.lt (num 0) p)) (e : Proof Γ (.eq (add p (two x)) (two w))) :
    Proof Γ (C (two s) M a (two x) (num 0)) := by
  have hi := leftLt e (Projection.powerLt b)
  have r := repeatIntro c (moveColumn l (sym e))
  have zero := zeroOfRepeatGap f hp hi r
  have bp := tailLess (leftLt (addSwap (two x) p) hi)
  have v := powerDifference h b e
  have dd : Proof Γ (dividesF (two s) (two s)) := divIntro (num 1) (sym (mulOneRight _))
  have dx : Proof Γ (dividesF (two x) (two x)) := divIntro (num 1) (sym (mulOneRight _))
  exact changeZero f dd v dx bp (tailLess hi) (sameResidue _ _) (sameResidue _ _) zero

theorem distinctPowers (f : Proof Γ (active (two s) M a))
    (h : Proof Γ (.lt x w)) (b : Proof Γ (.lt w s))
    (c : Proof Γ (C (two s) M a (two x) z)) (l : Proof Γ (C (two s) M a (two w) z)) :
    Proof Γ (.eq z (num 0)) := by
  apply Proof.mp ((entryProof (two s) M a (two x) z (num 0)).closed.mp c)
  change Proof Γ (C (two s) M a (two x) (num 0))
  let q := Form.eq (two w.lift) (add (two x.lift) (Laver.Arith.next (var 0)))
  apply Proof.exE (p := q) ((Proof.base (.ldef (two x) (two w))).fst.mp (Projection.powerLt h))
  rw [entryLift]
  have e := tr (addSwap (Laver.Arith.next (var 0)) (two x.lift))
    (sym (Proof.here q (raiseCtx Γ)))
  exact zeroFromPowerGap ((shiftActive f).more q) ((shiftLess h).more q)
    ((shiftLess b).more q) ((raiseEntry c).more q) ((raiseEntry l).more q)
    (positiveSucc (var 0)) e

end LTF.D.Internal.Step
