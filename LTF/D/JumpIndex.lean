import LTF.D.DoubleShift
import LTF.D.ImageColumn

/-! The first target column samples the given orbit at addresses
i + (H + 1) * 2^i. All terms are in the language of arithmetic. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Coordinates (shiftColumn readAt withWitness)
open LTF.D.Internal.Block (readSub raiseRel indexed totalDigits)

variable {n m : Nat} {Γ : Context n} {K H s M B V i : Term n}

def stride (H i : Term n) := mul (Laver.Arith.next H) (two i)
def landing (H i : Term n) := add i (stride H i)

theorem stridePos (H i : Term n) : Proof Γ (.lt (num 0) (stride H i)) :=
  Block.posMul (zeroBound H) (powPos i)

theorem strideStep (H i : Term n) :
    Proof Γ (.eq (stride H (Laver.Arith.next i)) (add (stride H i) (stride H i))) :=
  tr (mulL (Laver.Arith.next H) (.base (.powS (num 2) i)))
    (tr (sym (mulAssoc (Laver.Arith.next H) (two i) (num 2))) (twice (stride H i)))

theorem landingZero (H : Term n) :
    Proof Γ (.eq (landing H (num 0)) (Laver.Arith.next H)) :=
  tr (zeroPlus (stride H (num 0))) (tr (mulL (Laver.Arith.next H) (.base (.pow0 (num 2))))
    (mulOneRight (Laver.Arith.next H)))

theorem landingStep (H i : Term n) :
    Proof Γ (.eq (landing H (Laver.Arith.next i))
      (Laver.Arith.next (add (landing H i) (stride H i)))) :=
  tr (addL (Laver.Arith.next i) (strideStep H i))
    (tr (succAdd i (add (stride H i) (stride H i)))
      (addR (num 1) (sym (assoc i (stride H i) (stride H i)))))

def landingRel (H s B : Term n) : Form (n+2) :=
  readF s.lift.lift B.lift.lift (landing H.lift.lift (var 1)) (var 0)

def sampled (H s B V : Term n) : Form n :=
  Full.digitSpec s (Laver.Arith.next H) V (landingRel H s B)

def room (K H : Term n) : Form n :=
  below (Laver.Arith.next H) (.lt (landing H.lift (var 0)) K.lift)

theorem landingSub (H i : Term n) (σ : Laver.Arith.Sub n m) :
    (landing H i).sub σ = landing (H.sub σ) (i.sub σ) := by
  simp only [landing, stride, two, Laver.Arith.next, Term.sub]

theorem landingRelSub (H s B : Term n) (σ : Laver.Arith.Sub n m) :
    (landingRel H s B).sub σ.up.up = landingRel (H.sub σ) (s.sub σ) (B.sub σ) := by
  simp only [landingRel, readSub, landingSub, Term.sub, upTerm] <;> rfl

theorem landingIndexed (H s B i : Term n) :
    indexed (landingRel H s B) i = readF s.lift B.lift (landing H.lift i.lift) (var 0) := by
  simp only [indexed, landingRel, readSub, landingSub, Term.sub, upTerm, unplug] <;> rfl

theorem sampledSub (H s B V : Term n) (σ : Laver.Arith.Sub n m) :
    (sampled H s B V).sub σ = sampled (H.sub σ) (s.sub σ) (B.sub σ) (V.sub σ) := by
  simp only [sampled, Full.digitSpecSub, landingRelSub, Laver.Arith.next, Term.sub]

theorem roomSub (K H : Term n) (σ : Laver.Arith.Sub n m) :
    (room K H).sub σ = room (K.sub σ) (H.sub σ) := by
  simp only [room, below, Form.sub, landingSub, Laver.Arith.next, Term.sub, upTerm] <;> rfl

theorem raiseSample (h : Proof Γ (sampled H s B V)) :
    Proof (raiseCtx Γ) (sampled H.lift s.lift B.lift V.lift) := by
  have k := shiftProof h
  simp only [Form.lift, sampledSub, shiftEq] at k
  exact k

theorem raiseRoom (h : Proof Γ (room K H)) : Proof (raiseCtx Γ) (room K.lift H.lift) := by
  have k := shiftProof h
  simp only [Form.lift, roomSub, shiftEq] at k
  exact k

theorem roomAt (r : Proof Γ (room K H)) (h : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.lt (landing H i) K) := by
  have k := specializeBelow r h
  simp only [Form.inst, Form.sub, landingSub, Term.sub, unplug] at k
  exact k

theorem roomBase (r : Proof Γ (room K H)) : Proof Γ (.lt H K) :=
  ltTrans (selfNext H) (leftLt (sym (landingZero H)) (roomAt r (zeroBound H)))

theorem roomSource (r : Proof Γ (room K H)) (h : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.lt i K) :=
  ((ltLast i H K).closed.mp h).mp (roomBase r)

def joinedRead (H s B V i x : Term n) : Form n :=
  .and (.lt x s) (.and (readF s B (landing H i) x) (readF s V i x))

theorem sampleAt (v : Proof Γ (sampled H s B V)) (h : Proof Γ (.lt i (Laver.Arith.next H))) :
    Proof Γ (.ex (joinedRead H.lift s.lift B.lift V.lift i.lift (var 0))) := by
  have k := Full.getDigit (R := landingRel H s B) v h
  rw [landingIndexed] at k
  exact k

theorem raiseJoined {x : Term n} (h : Proof Γ (joinedRead H s B V i x)) :
    Proof (raiseCtx Γ) (joinedRead H.lift s.lift B.lift V.lift i.lift x.lift) :=
  .pair (shiftLess h.fst) (.pair (shiftRead h.snd.fst) (shiftRead h.snd.snd))

theorem sampleTotal (u : Proof Γ (column K s B)) (r : Proof Γ (room K H)) :
    Proof Γ (totalDigits s (Laver.Arith.next H) (landingRel H s B)) := by
  let b := Form.lt (var 0) (Laver.Arith.next H.lift)
  have l := (r.fresh.more b).mp (Proof.here b (raiseCtx Γ))
  let p := readF s.lift.lift B.lift.lift (landing H.lift.lift (var 1)) (var 0)
  have k := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have w := k
  unfold p at w
  rw [digitSplit] at w
  exact .gen (.intro (withWitness (p := p) (readAt ((shiftColumn u).more b) l) (.pair w.fst k)))

theorem sampleOrbit (f : Proof Γ (tableOK s M)) (u : Proof Γ (column K s B))
    (r : Proof Γ (room K H)) :
    Proof Γ (.ex (sampled H.lift s.lift B.lift (var 0))) := by
  have h := Full.collectDigits s (Laver.Arith.next H) (landingRel H s B) f.fst (sampleTotal u r)
  unfold Full.packedDigits at h
  simp only [raiseRel, landingRelSub, shiftEq] at h
  exact h

end LTF.D.Internal.Exact
