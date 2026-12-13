import LTF.D.LadderDigits

/-! Convert certified suffix translations into transports of all
H+1 digits. Only the target column needs an explicit upper bound. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var add)
open LTF.D.Internal.Coordinates (transport reindex)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Path (walk)

variable {n : Nat} {Γ : Context n} {H K s M B a b j t U V q i x y : Term n}

theorem pointLower (l : Proof Γ (.lt b (Laver.Arith.next (Laver.Arith.next H))))
    (j i : Term n) : Proof Γ (.neg (.lt (point H j i) b)) := by
  have r := notBack l
  exact .negI (ltOfNotGt (.here _ _) (r.more _)) (pointFloor H j i)

theorem moveLocation (p : Proof Γ (shifts K s M B b q a))
    (l : Proof Γ (.lt b (Laver.Arith.next (Laver.Arith.next H))))
    (h : Proof Γ (covered K H t)) (m : Proof Γ (.lt i (Laver.Arith.next H)))
    (u : Proof Γ (location H s B j U i x)) (v : Proof Γ (location H s B t V i y))
    (e : Proof Γ (.eq (point H t i) (add (point H j i) q))) : Proof Γ (hitF s M a U V i) := by
  have w := leftLt (sym e) (ltTrans (pointBound h m) (selfNext K))
  exact putHit u.snd.snd v.snd.snd (shiftAt p (pointLower l j i) w u.snd.fst (reindex v.snd.fst e))

theorem moveDigit (p : Proof Γ (shifts K s M B b q a))
    (l : Proof Γ (.lt b (Laver.Arith.next (Laver.Arith.next H))))
    (h : Proof Γ (covered K H t)) (m : Proof Γ (.lt i (Laver.Arith.next H)))
    (u : Proof Γ (rung H s B j U)) (v : Proof Γ (rung H s B t V))
    (e : Proof Γ (.eq (point H t i) (add (point H j i) q))) : Proof Γ (hitF s M a U V i) := by
  let r := location H.lift s.lift B.lift j.lift U.lift i.lift (var 0)
  let w := location H.lift.lift s.lift.lift B.lift.lift t.lift.lift V.lift.lift i.lift.lift (var 0)
  apply Proof.exE (p := r) (rungRead u m)
  rw [hitLift]
  have d := (shiftLess m).more r
  apply Proof.exE (p := w) (rungRead ((raiseRung v).more r) d)
  rw [hitLift]
  exact moveLocation ((raiseShifts ((raiseShifts p).more r)).more w)
    ((shiftLess ((shiftLess l).more r)).more w)
    ((raiseCovered ((raiseCovered h).more r)).more w) ((shiftLess d).more w)
    ((raiseLocation (Proof.here r (raiseCtx Γ))).more w) (Proof.here w _)
    ((shiftEqual ((shiftEqual e).more r)).more w)

theorem nextTransport (p : Proof Γ (shifts K s M B H (stride H H) a))
    (h : Proof Γ (covered K H (Laver.Arith.next j)))
    (u : Proof Γ (rung H s B j U)) (v : Proof Γ (rung H s B (Laver.Arith.next j) V)) :
    Proof Γ (transport H s M a U V) := by
  let r := Form.lt (var 0) (Laver.Arith.next H.lift)
  have l := ltTrans (Γ := r :: raiseCtx Γ) (selfNext H.lift) (selfNext _)
  exact .gen (.intro (moveDigit ((raiseShifts p).more r) l ((raiseCovered h).more r)
    (Proof.here r _) ((raiseRung u).more r) ((raiseRung v).more r)
    (pointNext H.lift j.lift (var 0))))

theorem sumTransport (p : Proof Γ (shifts K s M B (Laver.Arith.next H) (offset H t) a))
    (h : Proof Γ (covered K H (add j t)))
    (u : Proof Γ (rung H s B j U)) (v : Proof Γ (rung H s B (add j t) V)) :
    Proof Γ (transport H s M a U V) := by
  let r := Form.lt (var 0) (Laver.Arith.next H.lift)
  exact .gen (.intro (moveDigit ((raiseShifts p).more r) (selfNext (Laver.Arith.next H.lift))
    ((raiseCovered h).more r) (Proof.here r _) ((raiseRung u).more r)
    ((raiseRung v).more r) (pointSum H.lift j.lift t.lift (var 0))))

end LTF.D.Internal.Exact
