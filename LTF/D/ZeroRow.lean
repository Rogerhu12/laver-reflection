import LTF.D.Transport
import LTF.D.Cycle

/-! The identity row follows from the arithmetic certificate, including its
value in column zero. The proof works for any modulus larger than one. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n : Nat} {Γ : Context n} {d M : Term n}

theorem zeroInside (hd : Proof Γ (.lt (num 1) d)) : Proof Γ (.lt (num 0) d) :=
  ltTrans (rightLt (selfNext (num 0)) (sym (.base (.numeral 0)))) hd

theorem zeroOne (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d)) :
    Proof Γ (C d M (num 0) (num 1) (num 1)) := by
  have he : Proof Γ (.eq (Laver.Arith.next (num 0)) (num 1)) := sym (.base (.numeral 0))
  have k := firstAt d M (num 0) h (zeroInside hd)
  exact moveEntry (k.fst.mp (leftLt he hd)) he

theorem raiseEntry {a b x : Term n} (h : Proof Γ (C d M a b x)) :
    Proof (raiseCtx Γ) (C d.lift M.lift a.lift b.lift x.lift) := by
  have k := shiftProof h
  rw [entryLift] at k
  exact k

theorem zeroShift {b v : Term n} (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d))
    (hb : Proof Γ (.lt b d)) (ih : Proof Γ (C d M (num 0) b b))
    (k : Proof Γ (C d M b (num 1) v)) : Proof Γ (C d M (num 0) v v) := by
  have f := (dynamicStep d M (num 0) b b (num 1) v).closed.mp h
  have g := (f.mp (.pair (zeroInside hd) (.pair hb hd))).mp (.pair k (.pair ih (zeroOne h hd)))
  let R := Form.and (.lt (var 0) d.lift)
    (.and (C d.lift M.lift (num 0) v.lift (var 0)) (C d.lift M.lift b.lift (num 1) (var 0)))
  apply Proof.exE (p := R) g
  rw [entryLift]
  have x := Proof.here R (raiseCtx Γ)
  have e := ((entryProof d.lift M.lift b.lift (num 1) (var 0) v.lift).closed.mp
      x.snd.snd).mp ((raiseEntry k).more R)
  exact moveEntry x.snd.fst e

def identityAt (d M : Term n) : Form (n+1) :=
  C d.lift M.lift (num 0) (var 0) (var 0)

theorem identityInst (d M b : Term n) :
    (identityAt d M).inst b = C d M (num 0) b b := by
  simp only [identityAt, Form.inst, entrySub, Term.sub, unplug] <;> rfl

theorem zeroAdvance (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d)) :
    Proof (raiseCtx Γ) (boundedStep d (identityAt d M)) := by
  let p := identityAt d M
  let t := Laver.Arith.next (var 0 : Term (n+1))
  let bound := Form.lt t d.lift
  have k := (Proof.here bound (raiseCtx Γ)).more p
  have hb := ltTrans (selfNext (var 0)) k
  have f := ((validLift h).more bound).more p
  have e := (firstAt d.lift M.lift (var 0) f hb).fst.mp k
  apply Proof.intro
  apply Proof.intro
  simp only [identityAt, entrySub, Term.sub, skeep]
  exact zeroShift f (((shiftLess hd).more bound).more p) hb (.here p _) e

theorem zeroWrap (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d)) :
    Proof (raiseCtx Γ) (boundedWrap d (identityAt d M)) := by
  let p := identityAt d M
  let eq := Form.eq (Laver.Arith.next (var 0)) d.lift
  have k := (Proof.here eq (raiseCtx Γ)).more p
  have hb := rightLt (selfNext (var 0)) k
  have f := ((validLift h).more eq).more p
  have e := (firstAt d.lift M.lift (var 0) f hb).snd.mp k
  apply Proof.intro
  apply Proof.intro
  rw [identityInst, entryLift]
  exact zeroShift f (((shiftLess hd).more eq).more p) hb (.here p _) e

theorem zeroRow (h : Proof Γ (valid d M)) (hd : Proof Γ (.lt (num 1) d)) :
    Proof Γ (below d (identityAt d M)) := by
  refine cyclicBelow d _ hd ?_ (zeroAdvance h hd) (zeroWrap h hd)
  rw [identityInst]
  exact zeroOne h hd

theorem identityEntry {b : Term n} (h : Proof Γ (valid d M))
    (hd : Proof Γ (.lt (num 1) d)) (hb : Proof Γ (.lt b d)) :
    Proof Γ (C d M (num 0) b b) := by
  have k := specializeBelow (zeroRow h hd) hb
  rw [identityInst] at k
  exact k

def zeroRowSentence : Form 0 :=
  close (Form.imp (valid (var 1) (var 0)) (.imp (.lt (num 1) (var 1))
    (below (var 1) (identityAt (var 1) (var 0)))) : Form 2)

theorem zeroRowProof : PA zeroRowSentence := by
  let f := valid (var 1 : Term 2) (var 0)
  let b := Form.lt (num 1 : Term 2) (var 1)
  exact closeProof (n := 2) (.intro (.intro (zeroRow ((Proof.here f []).more b) (.here b [f]))))

end LTF.D.Internal.Step
