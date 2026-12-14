import LTF.D.TargetDigits

/-! Both tests use the same sequence code. The first test ranges
through len, while the second has precisely len transitions. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (usable chain orbit)
open LTF.D.Internal.Coordinates (withWitness track)
open LTF.D.Internal.Path (height)

variable {n : Nat} {Γ : Context n} {K H s M B J P X len i T k : Term n}

theorem raiseFour (p : Proof Γ (strideFour K H s M B P)) :
    Proof (raiseCtx Γ) (strideFour K.lift H.lift s.lift M.lift B.lift P.lift) :=
  raiseShifts p

theorem LadderData.usable (d : LadderData Γ K H s M B J)
    (r : Proof Γ (covered K H (targetIndex len))) (t : Proof Γ (targets len H s B X)) :
    Proof Γ (Supply.usable len H s M B X) := by
  let b := Form.lt (var 0) (Laver.Arith.next len.lift)
  have l := Proof.here b (raiseCtx Γ)
  have h := targetRoom (len := len.lift) ((raiseCovered r).more b) l
  let p := targetRead H.lift.lift s.lift.lift B.lift.lift X.lift.lift (var 1) (var 0)
  have a := Proof.here p (raiseCtx (b :: raiseCtx Γ))
  have v := ((d.up.more b).up.more p).access (i := var 1) ((raiseCovered h).more p) a.snd.fst
  have g := targetAt (i := var 0) ((raiseTargets t).more b) l
  apply Proof.gen
  apply Proof.intro
  apply withWitness (p := p) g
  exact .pair a.snd.snd v

theorem LadderData.chain (d : LadderData Γ K H s M B J)
    (p : Proof Γ (strideFour K H s M B P))
    (r : Proof Γ (covered K H (targetIndex len))) (t : Proof Γ (targets len H s B X)) :
    Proof Γ (Supply.chain len H s M P X) := by
  let b := Form.lt (var 0) len.lift
  let u := targetRead H.lift.lift s.lift.lift B.lift.lift X.lift.lift (var 1) (var 0)
  let v := targetRead H.lift.lift.lift s.lift.lift.lift B.lift.lift.lift X.lift.lift.lift
    (Laver.Arith.next (var 2)) (var 0)
  have l := Proof.here b (raiseCtx Γ)
  have j := (bothSucc (var 0) len.lift).closed.mp l
  have h := targetRoom (len := len.lift) ((raiseCovered r).more b) j
  have y := (raiseTargets t).more b
  have e := (d.up.more b).up.more u
  have a := (raiseTargetRead (Proof.here u (raiseCtx (b :: raiseCtx Γ)))).more v
  have c := Proof.here v (raiseCtx (u :: raiseCtx (b :: raiseCtx Γ)))
  have w := (raiseFour ((raiseFour p).more b)).more u
  have z := (e.up.more v).moveTarget (i := var 2) ((raiseFour w).more v)
    ((raiseCovered ((raiseCovered h).more u)).more v) a.snd.fst c.snd.fst
  have first := targetAt (i := var 0) y (ltTrans l (selfNext len.lift))
  have last := targetAt (i := Laver.Arith.next (var 1)) ((raiseTargets y).more u)
    ((shiftLess j).more u)
  apply Proof.gen
  apply Proof.intro
  apply withWitness (p := u) first
  apply withWitness (p := v) last
  exact .pair a.snd.snd (.pair c.snd.snd z)

theorem LadderData.orbit (d : LadderData Γ K H s M B J) : Proof Γ (Supply.orbit H s M B) := by
  let b := Form.lt (var 0) H.lift
  have k := ltTrans (Proof.here b (raiseCtx Γ)) ((shiftLess (roomBase d.bound)).more b)
  exact .pair d.run.fst (.gen (.intro ((d.run.snd.fresh.more b).mp k)))

theorem LadderData.track (d : LadderData Γ K (height k) s M B J)
    (p : Proof Γ (strideFour K (height k) s M B P))
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (t : Proof Γ (targets (Laver.Arith.next k) (height k) s B X))
    (a : Proof Γ (targetRead (height k) s B X (num 0) T)) :
    Proof Γ (Coordinates.track k s M B X T P) :=
  .pair d.table (.pair a.snd.snd (.pair d.base (.pair d.orbit
    (.pair (d.usable r t) (d.chain p r t)))))

end LTF.D.Internal.Exact
