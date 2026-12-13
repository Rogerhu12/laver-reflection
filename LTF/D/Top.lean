import LTF.D.Column

/-! A reading at any strictly earlier index is strictly below the cap.
The induction proceeds downward through the indices inside PA. -/
namespace LTF.D.Internal.Coordinates

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Block
open LTF.D.Internal.Supply (column)

variable {n m : Nat} {Γ : Context n} {H s U i x y t : Term n}

def lower (s U t i : Term n) : Form n :=
  .all (.imp (readF s.lift U.lift i.lift (var 0)) (.lt (var 0) t.lift))

def later (H s U t i : Term n) :=
  above H i (lower s.lift U.lift t.lift (var 0))

theorem lowerSub (s U t i : Term n) (σ : Laver.Arith.Sub n m) :
    (lower s U t i).sub σ = lower (s.sub σ) (U.sub σ) (t.sub σ) (i.sub σ) := by
  simp only [lower, Form.sub, readSub, Term.sub, upTerm] <;> rfl

theorem shiftLater (h : Proof Γ (later H s U t i)) :
    Proof (raiseCtx Γ) (later H.lift s.lift U.lift t.lift i.lift) := by
  have k := shiftProof h
  simp only [later, above, below, Form.lift, Form.sub, lowerSub, Term.sub, upTerm, shiftEq] at k
  exact k

theorem useLower (h : Proof Γ (lower s U t i)) (r : Proof Γ (readF s U i x)) :
    Proof Γ (.lt x t) := by
  have k := h.spec x
  simp only [Form.inst, Form.sub, readSub, Term.sub, unplug] at k
  exact k.mp r

theorem useLater (h : Proof Γ (later H s U t i))
    (b : Proof Γ (.lt (Laver.Arith.next i) H))
    (r : Proof Γ (readF s U (Laver.Arith.next i) y)) : Proof Γ (.lt y t) := by
  have k := specializeBelow h b
  simp only [Form.inst, Form.sub, lowerSub, Term.sub, unplug] at k
  exact useLower (k.mp (selfNext i)) r

theorem lastRead (h : Proof Γ (readF s U H t)) (eq : Proof Γ (.eq i H))
    (k : Proof Γ (readF s U i y)) : Proof Γ (.eq y t) := by
  have v := Proof.replace (readF s.lift U.lift (var 0) y.lift) eq
  simp only [Form.inst, readSub, Term.sub, unplug] at v
  exact functionalRead _ _ _ _ _ (v k) h

theorem compareNext (h : Proof Γ (later H s U t i))
    (top : Proof Γ (readF s U H t)) (hi : Proof Γ (.lt i H))
    (r : Proof Γ (readings s U i x y)) : Proof Γ (.lt x t) := by
  let b := Form.lt (Laver.Arith.next i) H
  apply Step.byCases b (.neg b) _ (.intro (.here _ _))
  · have k := useLater (h.more b) (.here b _) (r.snd.fst.more b)
    exact .intro (ltTrans (r.snd.snd.more b) k)
  · have e := antisymmGap (Laver.Arith.next i) H (Proof.here (.neg b) Γ)
      ((noReverseSucc hi).more _)
    exact .intro (rightLt (r.snd.snd.more _) (lastRead (top.more _) e (r.snd.fst.more _)))

theorem compareHere (col : Proof Γ (column H s U)) (top : Proof Γ (readF s U H t))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (later H s U t i))
    (rx : Proof Γ (readF s U i x)) : Proof Γ (.lt x t) := by
  let p := readings s.lift U.lift i.lift x.lift (var 0)
  apply Proof.exE (p := p) (nextAt col hi rx)
  simp only [Form.lift, Form.sub, shiftEq]
  exact compareNext (y := var 0) ((shiftLater h).more p)
    ((shiftRead top).more p) ((shiftLess hi).more p) (.here p _)

theorem lowerHere (col : Proof Γ (column H s U)) (top : Proof Γ (readF s U H t))
    (hi : Proof Γ (.lt i H)) (h : Proof Γ (later H s U t i)) :
    Proof Γ (lower s U t i) := by
  let p := readF s.lift U.lift i.lift (var 0)
  exact .gen (.intro (compareHere ((shiftColumn col).more p) ((shiftRead top).more p)
    ((shiftLess hi).more p) ((shiftLater h).more p) (.here p _)))

theorem strictlyBelow (col : Proof Γ (column H s U)) (top : Proof Γ (readF s U H t)) :
    Proof Γ (below H (lower s.lift U.lift t.lift (var 0))) := by
  apply downward H (lower s.lift U.lift t.lift (var 0))
  have e : insertAfter (lower s.lift U.lift t.lift (var 0)) =
      lower s.lift.lift U.lift.lift t.lift.lift (var 0) := by
    simp only [insertAfter, lowerSub, Term.sub, upTerm, shiftEq] <;> rfl
  unfold descentStep
  rw [e]
  let b := Form.lt (var 0) H.lift
  let q := later H.lift s.lift U.lift t.lift (var 0)
  exact .intro (.intro (lowerHere (i := var 0) (((shiftColumn col).more b).more q)
    (((shiftRead top).more b).more q) ((Proof.here b _).more q) (.here q _)))

theorem beforeTop (col : Proof Γ (column H s U)) (top : Proof Γ (readF s U H t))
    (hi : Proof Γ (.lt i H)) (r : Proof Γ (readF s U i x)) : Proof Γ (.lt x t) := by
  have k := specializeBelow (strictlyBelow col top) hi
  simp only [Form.inst, lowerSub, Term.sub, unplug] at k
  exact useLower k r

end LTF.D.Internal.Coordinates
