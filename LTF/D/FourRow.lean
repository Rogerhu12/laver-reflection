import LTF.D.TargetTrack

/-! Choose P at the actual first reading of C₁. In particular its
fixed interval ends at B_(H+1), independently of the final length. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Coordinates (fixedBefore reindex withWitness)
open LTF.D.Internal.Block (readSub)

variable {n m : Nat} {Γ : Context n} {K H s M B J L P x y : Term n}

def fourRow (K H s M B L P : Term n) : Form n :=
  .and (.lt P (two s)) (.and (fixedBefore s M P L) (strideFour K H s M B P))

def hasFourRow (K H s M B L : Term n) : Form n :=
  .ex (fourRow K.lift H.lift s.lift M.lift B.lift L.lift (var 0))

theorem fixedBeforeSub (s M P L : Term n) (σ : Laver.Arith.Sub n m) :
    (fixedBefore s M P L).sub σ = fixedBefore (s.sub σ) (M.sub σ) (P.sub σ) (L.sub σ) := by
  simp only [fixedBefore, Form.sub, readSub, fixesSub, Term.sub, upTerm] <;> rfl

theorem fourRowSub (K H s M B L P : Term n) (σ : Laver.Arith.Sub n m) :
    (fourRow K H s M B L P).sub σ = fourRow (K.sub σ) (H.sub σ) (s.sub σ)
      (M.sub σ) (B.sub σ) (L.sub σ) (P.sub σ) := by
  simp only [fourRow, Form.and, Form.sub, fixedBeforeSub, strideFour, shiftsSub,
    offsetSub, fourSub, two, Laver.Arith.next, Term.sub]

theorem raiseFourRow (p : Proof Γ (fourRow K H s M B L P)) :
    Proof (raiseCtx Γ) (fourRow K.lift H.lift s.lift M.lift B.lift L.lift P.lift) := by
  have h := shiftProof p
  simp only [Form.lift, fourRowSub, shiftEq] at h
  exact h

theorem fixesChange (f : Proof Γ (fixesF s M P x)) (e : Proof Γ (.eq x y)) :
    Proof Γ (fixesF s M P y) := by
  have k := Proof.replace (fixesF s.lift M.lift P.lift (var 0)) e
  simp only [Form.inst, fixesSub, Term.sub, unplug] at k
  exact k f

theorem cutAtHead (r : Proof Γ (readF s L (num 0) x)) (f : Proof Γ (fixesF s M P x)) :
    Proof Γ (fixedBefore s M P L) := by
  let p := readF s.lift L.lift (num 0) (var 0)
  have e := functionalRead _ _ _ _ _ ((shiftRead r).more p) (Proof.here p (raiseCtx Γ))
  exact .gen (.intro (fixesChange ((raiseFixes f).more p) e))

theorem LadderData.fromHead (d : LadderData Γ K H s M B J)
    (r : Proof Γ (joinedRead H s B L (num 0) x)) :
    Proof Γ (hasFourRow K H s M B L) := by
  have b := (bothSucc H K).closed.mp (roomBase d.bound)
  have t := reindex r.snd.fst (landingZero H)
  let p := shiftRow K.lift s.lift M.lift B.lift (Laver.Arith.next H.lift)
    (offset H.lift (four (n+1))) x.lift (var 0)
  have k := Proof.here p (raiseCtx Γ)
  have w := cutAtHead ((shiftRead r.snd.snd).more p) k.snd.fst
  exact withWitness (p := p) (suffixPower d.levels d.table d.col d.run b t (offset H (four n)))
    (.pair k.fst (.pair w k.snd.snd))

theorem LadderData.chooseP (d : LadderData Γ K H s M B J)
    (u : Proof Γ (rung H s B (num 0) L)) : Proof Γ (hasFourRow K H s M B L) := by
  let p := joinedRead H.lift s.lift B.lift L.lift (num 0) (var 0)
  apply Proof.exE (p := p) (sampleAt (rungStart u) (zeroBound H))
  simp only [Form.lift, hasFourRow, Form.ex, Form.sub, fourRowSub, Term.sub, shiftEq, upTerm]
  exact (d.up.more p).fromHead (Proof.here p _)

end LTF.D.Internal.Exact
