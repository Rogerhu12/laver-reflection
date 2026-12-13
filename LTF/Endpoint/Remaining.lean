import LTF.Endpoint.Rows
import LTF.A.DirectBridge
import LTF.B.Classify
import LTF.H.Formation
import LTF.H.Substitution
import LTF.H.ReadTruth

/-! The open sequents on the fixed interpretation. The only tape in
this interface is the checked pure ZF input used by the upper proof.
A visit construction can discharge cover without changing the plan.
The scope of a query alone does not give a witness of window. -/
namespace LTF.Endpoint
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (groups groupNames groupHistories tail initial readBlock semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

structure Remaining where
  c : B.UpperInput
  d : I.Coordinates
  cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover))
  beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block)
  one : Proof (semanticCtx Signs.truth) (Block.openBinder block)
  endAt : Proof (semanticCtx Signs.truth) (Block.matrix block)
  logic : r.Logical
  zf : r.ZF
  domain : q.Domain r.selected
  forward : q.Forward r.selected
  reverse : q.Reverse r.selected
  window : Proof r.selected available
  trim : a.Trim (r.qualified q)
  inc : a.Inclusion (r.qualified q)
  inv : a.Invariant (r.qualified q)
  top : r.Top q a
  down : r.Back
  mp : r.Apply
  gen : r.Generalize
  hc : Recode independent implementation
  ic : Recode implementation independent

private theorem bottom : r.Base := by
  change Proof r.selected (.imp (Signs.level.inst (.num 0)) (I.Lines.valid Signs.truth).lift)
  apply Proof.intro
  have h : Proof (Signs.level.inst (.num 0) :: r.selected)
      ((I.Lines.valid Signs.truth).lift.lift.inst (.num 0)) :=
    (Proof.here (Signs.level.inst (.num 0)) r.selected).fst.mp (.refl (.num 0))
  rw [Chase.fixed] at h
  exact h

private theorem high (h : Remaining) :
    Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) h.domain (E.Coded.decision _)
    h.forward h.reverse (unitRow h.domain h.window) h.trim upward h.inc h.inv h.top

private theorem lower (h : Remaining) : PA (.imp ltSentence I.reflection) := by
  have rd : r.Read := readBlock candidate extra block Signs.truth Signs.level
    h.beginning h.one h.endAt
  have matrix := r.readMatrix B.classify h.logic h.zf (high h) h.down bottom h.mp h.gen rd
  exact r.plan.lower h.d (Stages.merge r.plan.schedule.batch h.cover)
    (F.Joint.zero candidate (groups test)) (F.Joint.move candidate (groups test))
    (tail candidate (groups test) (groupHistories candidate test))
    matrix (groupNames candidate test) (initial candidate (groups test))

/-- The independent statement, conditional on just the outstanding
inputs at this revision. Neither direction is an input field. -/
theorem endpoint : Remaining → Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN) := by
  intro h
  have proof : I.target := .pair (lower h) (I.upperFromZF ⟨h.c⟩)
  exact (I.Direct.target_iff H.formation H.substitution h.hc H.readTruth
    A.Direct.formation A.Direct.substitution h.ic H.readTruthRev).mp proof

end LTF.Endpoint
