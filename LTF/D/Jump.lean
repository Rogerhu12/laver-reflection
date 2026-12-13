import LTF.D.JumpStep
import LTF.D.Threshold

/-! Existence of all the partial jump rows by a single internal induction.
The power for the new factor is taken at the next orbit digit, before
composing it with the old row. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (column tableOK)
open LTF.D.Internal.Step (composition composeRows)
open LTF.D.Internal.Coordinates (withWitness readAt shiftColumn)
open LTF.D.Internal.Path (walk raiseOK)
variable {n : Nat} {Γ : Context n} {K s M B H i a b t : Term n}

theorem jumpSeed (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K)) (H : Term n) :
    Proof Γ (hasJump K s M B H (num 0)) := by
  let p := shiftRow K.lift s.lift M.lift B.lift (num 0) (width H.lift (num 0))
    (num 0) (var 0)
  have r := powerAt (a := num 1) (j := num 0) levels f u (notLtZero s)
    (.pair f.snd.fst (.pair (Path.noHops _) (firstShift w))) (width H (num 0))
  have v := Proof.here p (raiseCtx Γ)
  exact withWitness (p := p) r (finishJumpRow (H := H.lift) (i := num 0)
    v.fst v.snd.snd (Path.noHops _))

theorem jumpCompose (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (bound : Proof Γ (.lt (Laver.Arith.next i) K))
    (cut : Proof Γ (readF s B (Laver.Arith.next i) t))
    (prev : Proof Γ (jumpRow K s M B H i a))
    (step : Proof Γ (shiftRow K s M B (Laver.Arith.next i) (width H i) t b)) :
    Proof Γ (hasJump K s M B H (Laver.Arith.next i)) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift a.lift b.lift (var 0))
  have k := Proof.here p (raiseCtx Γ)
  have d : JumpStep (p :: raiseCtx Γ) K.lift s.lift M.lift B.lift H.lift
      i.lift a.lift b.lift (var 0) t.lift :=
    ⟨(raiseLevels levels).more p, (raiseOK f).more p, (shiftColumn u).more p,
      (shiftLess bound).more p, (shiftRead cut).more p, (raiseJumpRow prev).more p,
      (raiseShiftRow step).more p, k.snd⟩
  exact withWitness (p := p) (composeRows f.snd.snd.snd f.snd.fst prev.fst step.fst)
    (d.result k.fst)

theorem jumpAtCut (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (bound : Proof Γ (.lt (Laver.Arith.next i) K))
    (cut : Proof Γ (readF s B (Laver.Arith.next i) t))
    (prev : Proof Γ (jumpRow K s M B H i a)) :
    Proof Γ (hasJump K s M B H (Laver.Arith.next i)) := by
  let p := shiftRow K.lift s.lift M.lift B.lift (Laver.Arith.next i.lift)
    (width H.lift i.lift) t.lift (var 0)
  have e := thresholdPowerAt levels f u w (ltTrans bound (selfNext K)) cut (width H i)
  apply Proof.exE (p := p) e
  rw [hasJumpLift]
  exact jumpCompose (i := i.lift) (b := var 0) ((raiseLevels levels).more p)
    ((raiseOK f).more p) ((shiftColumn u).more p) ((shiftLess bound).more p)
    ((shiftRead cut).more p) ((raiseJumpRow prev).more p) (Proof.here p _)

theorem jumpExtend (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (bound : Proof Γ (.lt (Laver.Arith.next i) K))
    (prev : Proof Γ (jumpRow K s M B H i a)) :
    Proof Γ (hasJump K s M B H (Laver.Arith.next i)) := by
  let p := readF s.lift B.lift (Laver.Arith.next i.lift) (var 0)
  apply Proof.exE (p := p) (readAt u bound)
  rw [hasJumpLift]
  exact jumpAtCut (i := i.lift) (t := var 0) ((raiseLevels levels).more p)
    ((raiseOK f).more p) ((shiftColumn u).more p) ((raiseRun w).more p)
    ((shiftLess bound).more p) (Proof.here p _) ((raiseJumpRow prev).more p)

theorem jumpNext (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (bound : Proof Γ (.lt (Laver.Arith.next i) K)) (prev : Proof Γ (hasJump K s M B H i)) :
    Proof Γ (hasJump K s M B H (Laver.Arith.next i)) := by
  let p := jumpRow K.lift s.lift M.lift B.lift H.lift i.lift (var 0)
  apply Proof.exE (p := p) prev
  rw [hasJumpLift]
  exact jumpExtend (i := i.lift) (a := var 0) ((raiseLevels levels).more p)
    ((raiseOK f).more p) ((shiftColumn u).more p) ((raiseRun w).more p)
    ((shiftLess bound).more p) (Proof.here p _)

theorem jumpAt (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column K s B)) (w : Proof Γ (walk s B s M K))
    (hi : Proof Γ (.lt i K)) (H : Term n) : Proof Γ (hasJump K s M B H i) := by
  let p := Form.imp (.lt (var 0) K.lift) (hasJump K.lift s.lift M.lift B.lift H.lift (var 0))
  have all : Proof Γ (.all p) := by
    refine .mp (.mp (.base (.induction p)) ?_) (.gen (.intro ?_))
    · simp only [p, Form.inst, Form.sub, hasJumpSub, Term.sub, unplug]
      exact .intro ((jumpSeed levels f u w H).more _)
    · let b := Form.lt (Laver.Arith.next (var 0)) K.lift
      have r := Proof.here b (p :: raiseCtx Γ)
      have v := ((Proof.here p (raiseCtx Γ)).more b).mp (ltTrans (selfNext _) r)
      simp only [p, Form.sub, hasJumpSub, Term.sub, skeep]
      exact .intro (jumpNext (i := var 0) (((raiseLevels levels).more p).more b)
        (((raiseOK f).more p).more b) (((shiftColumn u).more p).more b)
        (((raiseRun w).more p).more b) r v)
  have v := all.spec i
  simp only [p, Form.inst, Form.sub, hasJumpSub, Term.sub, unplug] at v
  exact v.mp hi

end LTF.D.Internal.Exact
