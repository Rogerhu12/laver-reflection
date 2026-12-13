import LTF.D.TargetIndex

/-! Each target is accessible from B. The four-step row supplies
the very same transport as the pair of target readings. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (moved)

variable {n : Nat} {Γ : Context n} {K H s M B J P i U V : Term n}

def predecessor (i : Term n) := add (tick 7 (num 0)) (mul (four n) i)
def strideFour (K H s M B P : Term n) :=
  shifts K s M B (Laver.Arith.next H) (offset H (four n)) P

theorem targetPred (i : Term n) :
    Proof Γ (.eq (targetIndex i) (Laver.Arith.next (predecessor i))) :=
  succAdd (tick 7 (num 0)) (mul (four n) i)

theorem LadderData.access (d : LadderData Γ K H s M B J)
    (r : Proof Γ (covered K H (targetIndex i))) (v : Proof Γ (rung H s B (targetIndex i) V)) :
    Proof Γ (accessible H s M B V) := by
  have h := coveredChange (targetPred i) r
  have k := rungChange (targetPred i) v
  let p := rung H.lift s.lift B.lift (predecessor i.lift) (var 0)
  apply Proof.exE (p := p) (getRung d.table d.col (coveredPrev h))
  simp only [Form.lift, accessibleSub, shiftEq]
  have w := (d.up.more p).adjacent (predecessor i.lift)
  exact (useLaw w ((raiseCovered h).more p) (Proof.here p _) ((raiseRung k).more p)).snd.fst

theorem LadderData.moveTarget (d : LadderData Γ K H s M B J)
    (p : Proof Γ (strideFour K H s M B P))
    (h : Proof Γ (covered K H (targetIndex (Laver.Arith.next i))))
    (u : Proof Γ (rung H s B (targetIndex i) U))
    (v : Proof Γ (rung H s B (targetIndex (Laver.Arith.next i)) V)) :
    Proof Γ (moved H s M P U V) := by
  have r := coveredChange (targetStep i) h
  have w := rungChange (targetStep i) v
  have q := d.span 3 r u w
  exact .pair q.snd.snd (fourTransport p r u w)

end LTF.D.Internal.Exact
