import LTF.D.FirstEdge
import LTF.D.SyncBands

/-! Select a single orbit long enough for all five initial images and
two further images per path step. All choices are made inside PA. -/
namespace LTF.D.Internal.Exact.Sync

open Laver.Arith
open Laver.Arith.Term (num var add mul)
open LTF.D.Internal.Supply (edge column tableOK radix)
open LTF.D.Internal.Coordinates (transport transportAt shiftColumn readAt withWitness reindex)
open LTF.D.Internal.Block (readSub readLift)
open LTF.D.Internal.Step (C composition)

variable {n m : Nat} {Γ : Context n}
variable {H K s M B a b c i j x y z U V W T L R P k D A X Y Z len : Term n}

open LTF.D.Internal.Path (height walk)

def stride (k : Term n) := width (height k) (height k)
def lengthNeeded (k : Term n) := Laver.Arith.next (cost k (stride k))

theorem initialRoom (k : Term n) :
    Proof Γ (.lt (add (height k) (stride k)) (lengthNeeded k)) := by
  have v : Proof Γ (.lt (cost k (stride k)) (lengthNeeded k)) := selfNext _
  exact headLess (headLess (headLess (headLess (headLess v))))

theorem shortOrbit (w : Proof Γ (walk s B s M K)) (h : Proof Γ (.lt H K)) :
    Proof Γ (walk s B s M H) := by
  let p := Form.lt (var 0) H.lift
  have l := ltTrans (Proof.here p (raiseCtx Γ)) ((shiftLess h).more p)
  exact .pair w.fst (.gen (.intro ((w.snd.fresh.more p).mp l)))

theorem fromDriver (k : Term n) (d : Driver Γ s M a b P)
    (u : Proof Γ (column (lengthNeeded k) s B))
    (w : Proof Γ (walk s B s M (lengthNeeded k)))
    (j : Proof Γ (jumpRow (lengthNeeded k) s M B (height k) (height k) a)) :
    Proof Γ (goal k) := by
  have h := initialRoom (Γ := Γ) k
  have low := headLess h
  have v := columnPrefix u (ltTrans low (selfNext _))
  have c : Course Γ (height k) (lengthNeeded k) s M B a b P (stride k) :=
    ⟨d, u, v, j.snd.fst⟩
  have plan : Plan Γ k (lengthNeeded k) s M B a b P (stride k) :=
    ⟨c, shortOrbit w low, selfNext _⟩
  let p := arrival (height k.lift) s.lift M.lift B.lift a.lift B.lift (var 0)
    (first (height k.lift) (stride k.lift))
  apply Proof.exE (p := p) (c.launch h)
  rw [goalLift]
  have z := Proof.here p (raiseCtx Γ)
  have e := plan.under p
  have firstEdge := initialEdge (L := var 0) e.route.drv.levels e.route.drv.table
    e.route.col ((raiseRun w).more p) (initialRoom k.lift) ((raiseJumpRow j).more p)
    z.snd.snd.fst
  exact e.fromL (L := var 0) (.pair z firstEdge)

theorem chooseDriver (k : Term n) (levels : Proof Γ (allLevels n))
    (f : Proof Γ (tableOK s M)) (u : Proof Γ (column (lengthNeeded k) s B))
    (w : Proof Γ (walk s B s M (lengthNeeded k)))
    (j : Proof Γ (jumpRow (lengthNeeded k) s M B (height k) (height k) a))
    (bnd : Proof Γ (.lt b (two s))) (e : Proof Γ (C (two s) M a a b)) :
    Proof Γ (goal k) := by
  let p := Form.and (.lt (var 0) (two s.lift))
    (composition (two s.lift) M.lift b.lift b.lift (var 0))
  apply Proof.exE (p := p) (Step.composeRows f.snd.snd.snd f.snd.fst bnd bnd)
  rw [goalLift]
  have v := Proof.here p (raiseCtx Γ)
  have d : Driver (p :: raiseCtx Γ) s.lift M.lift a.lift b.lift (var 0) :=
    ⟨⟨(raiseLevels levels).more p, (Path.raiseOK f).more p,
      (shiftLess bnd).more p, v.snd⟩, (shiftLess j.fst).more p, (Step.raiseEntry e).more p, v.fst⟩
  exact fromDriver k.lift d ((shiftColumn u).more p) ((raiseRun w).more p)
    ((raiseJumpRow j).more p)

theorem squareJump (k : Term n) (levels : Proof Γ (allLevels n))
    (f : Proof Γ (tableOK s M)) (u : Proof Γ (column (lengthNeeded k) s B))
    (w : Proof Γ (walk s B s M (lengthNeeded k)))
    (j : Proof Γ (jumpRow (lengthNeeded k) s M B (height k) (height k) a)) :
    Proof Γ (goal k) := by
  let p := Step.datum (two s.lift) M.lift a.lift a.lift (var 0)
  apply Proof.exE (p := p) (Step.findEntry f.snd.snd.snd f.snd.fst j.fst j.fst)
  rw [goalLift]
  have e := Proof.here p (raiseCtx Γ)
  exact chooseDriver (b := var 0) k.lift ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn u).more p) ((raiseRun w).more p) ((raiseJumpRow j).more p) e.fst e.snd.fst

theorem fromOrbit (k : Term n) (levels : Proof Γ (allLevels n))
    (f : Proof Γ (tableOK s M)) (w : Proof Γ (walk s B s M (lengthNeeded k))) :
    Proof Γ (goal k) := by
  have u := strictColumn levels f w
  have h := headLess (initialRoom (Γ := Γ) k)
  let p := jumpRow (lengthNeeded k.lift) s.lift M.lift B.lift
    (height k.lift) (height k.lift) (var 0)
  apply Proof.exE (p := p) (jumpAt levels f u w h (height k))
  rw [goalLift]
  exact squareJump (a := var 0) k.lift ((raiseLevels levels).more p) ((Path.raiseOK f).more p)
    ((shiftColumn u).more p) ((raiseRun w).more p) (Proof.here p _)

theorem fromStage (k : Term n) (levels : Proof Γ (allLevels n))
    (st : Proof Γ (Path.stage (lengthNeeded k) s M)) : Proof Γ (goal k) := by
  let p := Path.ends s.lift s.lift M.lift (lengthNeeded k.lift) (var 0)
  let q := Path.route s.lift.lift s.lift.lift M.lift.lift (lengthNeeded k.lift.lift)
    (var 1) (var 0)
  apply Proof.exE (p := p) (Path.specializeStage st (noSelf s))
  rw [goalLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [goalLift]
  exact fromOrbit (B := var 1) k.lift.lift ((raiseLevels ((raiseLevels levels).more p)).more q)
    ((Path.raiseOK ((Path.raiseOK st.fst).more p)).more q) (Proof.here q _).snd.fst

theorem atLength (k : Term n) (levels : Proof Γ (allLevels n))
    (rich : Proof Γ (Path.rich n)) : Proof Γ (goal k) := by
  have f := (Path.induct rich).spec (lengthNeeded k)
  simp only [Form.inst, Path.reachableSub, Term.sub] at f
  let p := Path.level (lengthNeeded k.lift) (var 0)
  let q := Path.stage (lengthNeeded k.lift.lift) (var 1) (var 0)
  apply Proof.exE (p := p) f
  rw [goalLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [goalLift]
  exact fromStage (s := var 1) (M := var 0) k.lift.lift
    ((raiseLevels ((raiseLevels levels).more p)).more q) (Proof.here q _)

theorem blockProof : PA Coordinates.blockSentence := by
  have h := Proof.here ltSentence []
  have rich : Proof [ltSentence] (Path.rich 0) := (ltSegment.more ltSentence).mp h
  have levels := (levelsProof.more ltSentence).mp h
  apply Proof.intro
  apply Proof.gen
  change Proof _ Coordinates.blockAtLength
  rw [← goalEq]
  exact atLength (var 0) (raiseLevels levels) (Path.raiseRich rich)

end LTF.D.Internal.Exact.Sync

namespace LTF.D.Internal.Supply

open Laver.Arith

theorem dataProof : PA dataSentence := Coordinates.blockData.mp Exact.Sync.blockProof

theorem trialProof : PA supply := packTrial.mp dataProof
theorem windowProof : PA supply3 := packWindow.mp dataProof
theorem tripleProof : PA supply5 := packTriple.mp dataProof

end LTF.D.Internal.Supply
