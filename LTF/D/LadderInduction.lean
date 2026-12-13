import LTF.D.LadderPair

/-! Arithmetic induction for adjacent columns. Neither endpoint is
chosen until after the index has been fixed. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)

variable {n m : Nat} {Γ : Context n} {K H s M B J U V j : Term n}

def pairInput (K H s B j U V : Term n) : Form n :=
  .and (covered K H (Laver.Arith.next j))
    (.and (rung H s B j U) (rung H s B (Laver.Arith.next j) V))

def pairLaw (K H s M B j : Term n) : Form n :=
  .all (.all (.imp (pairInput K.lift.lift H.lift.lift s.lift.lift B.lift.lift j.lift.lift
    (var 1) (var 0)) (linked H.lift.lift s.lift.lift M.lift.lift B.lift.lift (var 1) (var 0))))

theorem pairInputSub (K H s B j U V : Term n) (σ : Laver.Arith.Sub n m) :
    (pairInput K H s B j U V).sub σ = pairInput (K.sub σ) (H.sub σ)
      (s.sub σ) (B.sub σ) (j.sub σ) (U.sub σ) (V.sub σ) := by
  simp only [pairInput, Form.and, Form.sub, coveredSub, rungSub, Laver.Arith.next, Term.sub]

theorem pairLawSub (K H s M B j : Term n) (σ : Laver.Arith.Sub n m) :
    (pairLaw K H s M B j).sub σ =
    pairLaw (K.sub σ) (H.sub σ) (s.sub σ) (M.sub σ) (B.sub σ) (j.sub σ) := by
  simp only [pairLaw, Form.sub, pairInputSub, linkedSub, upTerm, Term.sub] <;> rfl

theorem raiseLaw (h : Proof Γ (pairLaw K H s M B j)) :
    Proof (raiseCtx Γ) (pairLaw K.lift H.lift s.lift M.lift B.lift j.lift) := by
  have k := shiftProof h
  simp only [Form.lift, pairLawSub, shiftEq] at k
  exact k

theorem useLaw (h : Proof Γ (pairLaw K H s M B j))
    (r : Proof Γ (covered K H (Laver.Arith.next j))) (u : Proof Γ (rung H s B j U))
    (v : Proof Γ (rung H s B (Laver.Arith.next j) V)) : Proof Γ (linked H s M B U V) := by
  unfold pairLaw at h
  have k := h.spec U
  simp only [Form.inst, Form.sub, pairInputSub, linkedSub, Term.sub, upTerm, unplug] at k
  change Proof Γ (.all (.imp (pairInput K.lift H.lift s.lift B.lift j.lift U.lift (var 0))
    (linked H.lift s.lift M.lift B.lift U.lift (var 0)))) at k
  have t := k.spec V
  simp only [Form.inst, Form.sub, pairInputSub, linkedSub, Term.sub, unplug] at t
  exact t.mp (.pair r (.pair u v))

theorem LadderData.startLaw (d : LadderData Γ K H s M B J) :
    Proof Γ (pairLaw K H s M B (num 0)) := by
  let p := pairInput K.lift.lift H.lift.lift s.lift.lift B.lift.lift (num 0) (var 1) (var 0)
  have k := Proof.here p (raiseCtx (raiseCtx Γ))
  exact .gen (.gen (.intro ((d.up.up.more p).first k.fst k.snd.fst k.snd.snd)))

theorem LadderData.linkNext (d : LadderData Γ K H s M B J)
    (h : Proof Γ (pairLaw K H s M B j))
    (k : Proof Γ (pairInput K H s B (Laver.Arith.next j) U V)) :
    Proof Γ (linked H s M B U V) := by
  let p := rung H.lift s.lift B.lift j.lift (var 0)
  apply Proof.exE (p := p) (getRung d.table d.col (coveredPrev (coveredPrev k.fst)))
  rw [linkedLift]
  have l := (raiseCovered k.fst).more p
  have u := (raiseRung k.snd.fst).more p
  have w := Proof.here p (raiseCtx Γ)
  have r := useLaw ((raiseLaw h).more p) (coveredPrev l) w u
  exact (d.up.more p).liftPair l w u ((raiseRung k.snd.snd).more p) r

theorem LadderData.nextLaw (d : LadderData Γ K H s M B J)
    (h : Proof Γ (pairLaw K H s M B j)) :
    Proof Γ (pairLaw K H s M B (Laver.Arith.next j)) := by
  let p := pairInput K.lift.lift H.lift.lift s.lift.lift B.lift.lift
    (Laver.Arith.next j.lift.lift) (var 1) (var 0)
  exact .gen (.gen (.intro ((d.up.up.more p).linkNext
    ((raiseLaw (raiseLaw h)).more p) (Proof.here p _))))

theorem LadderData.adjacent (d : LadderData Γ K H s M B J) (j : Term n) :
    Proof Γ (pairLaw K H s M B j) := by
  let p := pairLaw K.lift H.lift s.lift M.lift B.lift (var 0)
  have t : Proof Γ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, pairLawSub, Term.sub, unplug]
      exact d.startLaw
    · simp only [p, pairLawSub, Term.sub, skeep]
      exact (d.up.more p).nextLaw (j := var 0) (Proof.here p _)
  have k := t.spec j
  simp only [p, Form.inst, pairLawSub, Term.sub, unplug] at k
  exact k

end LTF.D.Internal.Exact
