import LTF.D.BlockIntro

/-! Select the four required rungs by their actual arithmetic
addresses. Only the last target needs a bound on the orbit. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (num var)
open LTF.D.Internal.Path (height walk)
open LTF.D.Internal.Coordinates (shiftColumn)
open LTF.D.Internal.Supply (tableOK column)

variable {n : Nat} {Γ : Context n} {k K s M B J L U R : Term n}

theorem LadderData.addSixth (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (l : Proof Γ (rung (height k) s B (num 0) L))
    (u : Proof Γ (rung (height k) s B (tick 1 (num 0)) U))
    (v : Proof Γ (rung (height k) s B (tick 4 (num 0)) R)) :
    Proof Γ (demand k) := by
  have h := coveredDrop (j := tick 5 (num 0)) 3 (initialRoom r)
  let p := rung (height k.lift) s.lift B.lift (tick 5 (num 0)) (var 0)
  apply Proof.exE (p := p) (getRung d.table d.col h)
  rw [demandLift]
  exact (d.up.more p).fromBands (k := k.lift) (L := L.lift) (U := U.lift)
    (R := R.lift) (V := var 0) ((raiseCovered r).more p)
    ⟨(raiseRung l).more p, (raiseRung u).more p, (raiseRung v).more p, Proof.here p _⟩

theorem LadderData.addFifth (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (l : Proof Γ (rung (height k) s B (num 0) L))
    (u : Proof Γ (rung (height k) s B (tick 1 (num 0)) U)) :
    Proof Γ (demand k) := by
  have h := coveredDrop (j := tick 4 (num 0)) 4 (initialRoom r)
  let p := rung (height k.lift) s.lift B.lift (tick 4 (num 0)) (var 0)
  apply Proof.exE (p := p) (getRung d.table d.col h)
  rw [demandLift]
  exact (d.up.more p).addSixth (k := k.lift) ((raiseCovered r).more p)
    ((raiseRung l).more p) ((raiseRung u).more p) (Proof.here p _)

theorem LadderData.addSecond (d : LadderData Γ K (height k) s M B J)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (l : Proof Γ (rung (height k) s B (num 0) L)) :
    Proof Γ (demand k) := by
  have h := coveredDrop (j := tick 1 (num 0)) 7 (initialRoom r)
  let p := rung (height k.lift) s.lift B.lift (tick 1 (num 0)) (var 0)
  apply Proof.exE (p := p) (getRung d.table d.col h)
  rw [demandLift]
  exact (d.up.more p).addFifth (k := k.lift) ((raiseCovered r).more p)
    ((raiseRung l).more p) (Proof.here p _)

theorem fromFirstRung (d : JumpData Γ K (height k) s M B L)
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k))))
    (l : Proof Γ (rung (height k) s B (num 0) L)) : Proof Γ (demand k) := by
  let p := jumpRow K.lift (height k.lift) s.lift M.lift B.lift L.lift (height k.lift) (var 0)
  apply Proof.exE (p := p) (d.reach (selfNext (height k)))
  rw [demandLift]
  have g := d.up.more p
  have a := Proof.here p (raiseCtx Γ)
  have w : LadderData (p :: raiseCtx Γ) K.lift (height k.lift) s.lift M.lift B.lift (var 0) :=
    ⟨g.levels, g.table, g.col, g.run, g.bound, a.fst, a.snd.fst⟩
  exact w.addSecond (k := k.lift) ((raiseCovered r).more p) ((raiseRung l).more p)

theorem fromOrbit (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (c : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (r : Proof Γ (covered K (height k) (targetIndex (Laver.Arith.next k)))) :
    Proof Γ (demand k) := by
  have h := coveredDrop (j := num 0) 8 (initialRoom r)
  let p := rung (height k.lift) s.lift B.lift (num 0) (var 0)
  apply Proof.exE (p := p) (getRung f c h)
  rw [demandLift]
  have u := Proof.here p (raiseCtx Γ)
  have d : JumpData (p :: raiseCtx Γ) K.lift (height k.lift) s.lift M.lift B.lift (var 0) :=
    ⟨(raiseLevels levels).more p, (Path.raiseOK f).more p, (shiftColumn c).more p,
      (raiseRun w).more p, (raiseRoom (coveredRoom r)).more p, rungStart u⟩
  exact fromFirstRung (k := k.lift) d ((raiseCovered r).more p) u

end LTF.D.Internal.Exact
