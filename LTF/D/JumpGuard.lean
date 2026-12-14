import LTF.D.JumpInduction

/-! The image of the last target digit of each prefix is exactly
one orbit step short of the next target. In particular the PA guard
is obtained from a strict inequality. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Coordinates (readAt reindex withWitness)

variable {n : Nat} {Γ : Context n} {K H s M B V i a x y : Term n}

theorem JumpData.cap (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpRow K H s M B V i a))
    (l : Proof Γ (joinedRead H s B V i x))
    (r : Proof Γ (joinedRead H s B V (Laver.Arith.next i) y)) :
    Proof Γ (capped s M a x y) := by
  let j := add (landing H i) (stride H i)
  have e := landingStep (Γ := Γ) H i
  have w := leftLt (sym e) (roomAt d.bound ((bothSucc i H).closed.mp h))
  have t := ltTrans (selfNext j) w
  have m := reindex r.snd.fst e
  have b := noReverse (Block.afterAdd (Γ := Γ) i (stridePos H i))
  let p := readF s.lift B.lift j.lift (var 0)
  apply Proof.exE (p := p) (readAt d.col t)
  rw [cappedLift]
  have u := Proof.here p (raiseCtx Γ)
  have g := columnStrict (d.up.more p).col (selfNext j.lift)
    ((shiftLess (ltTrans w (selfNext K))).more p) u ((shiftRead m).more p)
  have c := shiftProof b
  simp only [Form.lift, Form.sub, shiftEq] at c
  have z := shiftAt ((raiseShifts v.snd.fst).more p) (c.more p)
    ((shiftLess (ltTrans t (selfNext K))).more p) ((shiftRead l.snd.fst).more p) u
  exact capIntro z (noReverse g)

theorem JumpData.guard (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) (v : Proof Γ (jumpRow K H s M B V i a)) :
    Proof Γ (guardF s M a V i) := by
  let p := joinedRead H.lift s.lift B.lift V.lift i.lift (var 0)
  let q := joinedRead H.lift.lift s.lift.lift B.lift.lift V.lift.lift
    (Laver.Arith.next i.lift.lift) (var 0)
  apply Proof.exE (p := p) (sampleAt d.sample (ltTrans h (selfNext H)))
  rw [guardLift]
  have e := d.up.more p
  have b := (shiftLess h).more p
  apply Proof.exE (p := q) (sampleAt e.sample ((bothSucc i.lift H.lift).closed.mp b))
  rw [guardLift]
  have l := (raiseJoined (Proof.here p (raiseCtx Γ))).more q
  have r := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact putGuard l.snd.snd r.snd.snd ((e.up.more q).cap ((shiftLess b).more q)
    ((raiseJumpRow ((raiseJumpRow v).more p)).more q) l r)

theorem JumpData.witness (d : JumpData Γ K H s M B V)
    (h : Proof Γ (.lt i H)) : Proof Γ (hasRowAt s M (num 0) B V i) := by
  let p := jumpRow K.lift H.lift s.lift M.lift B.lift V.lift i.lift (var 0)
  have k := Proof.here p (raiseCtx Γ)
  have g := (d.up.more p).guard ((shiftLess h).more p) k
  exact withWitness (p := p) (d.reach (ltTrans h (selfNext H)))
    (.pair (.pair k.fst (Path.noHops _)) (.pair k.snd.snd g))

theorem JumpData.witnesses (d : JumpData Γ K H s M B V) :
    Proof Γ (witnessesF H s M (num 0) B V) := by
  rw [rowsEq]
  let p := Form.lt (var 0) H.lift
  exact .gen (.intro ((d.up.more p).witness (Proof.here p _)))

theorem JumpData.edge (d : JumpData Γ K H s M B V) : Proof Γ (Supply.edge H s M B V) := by
  let p := readF s.lift B.lift H.lift (var 0)
  let q := joinedRead H.lift.lift s.lift.lift B.lift.lift V.lift.lift (num 0) (var 0)
  apply Proof.exE (p := p) (readAt d.col (roomBase d.bound))
  rw [edgeLift]
  have e := d.up.more p
  apply Proof.exE (p := q) (sampleAt e.sample (zeroBound H.lift))
  rw [edgeLift]
  have f := e.up.more q
  have r := (shiftRead (Proof.here p (raiseCtx Γ))).more q
  have k := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  have v := reindex k.snd.fst (landingZero H.lift.lift)
  have b := (bothSucc H.lift.lift K.lift.lift).closed.mp (roomBase f.bound)
  have g := columnStrict f.col (selfNext H.lift.lift) b r v
  exact putEdge f.run.fst r k.snd.snd g f.witnesses

end LTF.D.Internal.Exact
