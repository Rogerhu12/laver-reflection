import LTF.D.JumpRow

/-! Bounded arithmetic induction on the length of the transported prefix.
The bound and the length are both terms. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Coordinates (readAt)

variable {n : Nat} {Γ : Context n} {K H s M B V i a x : Term n}

theorem JumpData.withCut (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpRow K H s M B V i a))
    (r : Proof Γ (readF s B (Laver.Arith.next i) x)) :
    Proof Γ (jumpAt K H s M B V (Laver.Arith.next i)) := by
  have l := ltTrans h (roomBase d.bound)
  let p := shiftRow K.lift s.lift M.lift B.lift (Laver.Arith.next i.lift)
    (stride H.lift i.lift) x.lift (var 0)
  apply Proof.exE (p := p) (suffixPower d.levels d.table d.col d.run
    ((bothSucc i K).closed.mp l) r (stride H i))
  rw [jumpLift]
  exact (d.up.more p).combine ((shiftLess h).more p) ((raiseJumpRow v).more p)
    ((shiftRead r).more p) (Proof.here p _)

theorem JumpData.withRow (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpRow K H s M B V i a)) :
    Proof Γ (jumpAt K H s M B V (Laver.Arith.next i)) := by
  have l := roomSource d.bound ((bothSucc i H).closed.mp h)
  let p := readF s.lift B.lift (Laver.Arith.next i.lift) (var 0)
  apply Proof.exE (p := p) (readAt d.col l)
  rw [jumpLift]
  exact (d.up.more p).withCut ((shiftLess h).more p) ((raiseJumpRow v).more p) (Proof.here p _)

theorem JumpData.advance (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpAt K H s M B V i)) :
    Proof Γ (jumpAt K H s M B V (Laver.Arith.next i)) := by
  let p := jumpRow K.lift H.lift s.lift M.lift B.lift V.lift i.lift (var 0)
  apply Proof.exE (p := p) v
  rw [jumpLift]
  exact (d.up.more p).withRow ((shiftLess h).more p) (Proof.here p _)

theorem JumpData.reach (d : JumpData Γ K H s M B V)
    (l : Proof Γ (.lt i (Laver.Arith.next H))) : Proof Γ (jumpAt K H s M B V i) := by
  let p := jumpAt K.lift H.lift s.lift M.lift B.lift V.lift (var 0)
  have seed : Proof Γ (p.inst (num 0)) := by
    simp only [p, Form.inst, jumpAtSub, Term.sub, unplug]
    exact d.start
  have step : Proof Γ (stays i p) := by
    let b := Form.lt (var 0) i.lift
    have e : Proof Γ (.neg (.lt H i)) := .negI (l.more _) (noReverseSucc (.here _ _))
    have w := shiftProof e
    simp only [Form.lift, Form.sub, shiftEq] at w
    have u := ltOfNotGt (Proof.here b (raiseCtx Γ)) (w.more b)
    apply Proof.gen
    apply Proof.intro
    apply Proof.intro
    simp only [p, jumpAtSub, Term.sub, skeep]
    exact ((d.up.more b).more p).advance (i := var 0) (u.more p) (Proof.here p _)
  have k := ((propagate i p).closed.mp seed).mp step
  simp only [p, Form.inst, jumpAtSub, Term.sub, unplug] at k
  exact k

end LTF.D.Internal.Exact
