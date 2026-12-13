import LTF.Endpoint.Remaining
import LTF.L1.Assembly

/-! Specialization of the six L1 deductions to H5. The fixed reading,
record and levels are imported once. No new target is defined here. -/
namespace LTF.Endpoint.FromL1
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (groups groupNames groupHistories tail initial readBlock semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

abbrev Leaves := L1.Leaves r q a

example : L1.Clock.visit = available := rfl
example : q.len = E.Coded.length := rfl
example : r = F.Joint.Decode.reading candidate (F.Joint.Decode.linked extra block)
    Signs.truth Signs.level := rfl

/-- The record for the fixed copy is supplied by H5 at L1's exact
window. Both zero cells are tested at one and the same time. -/
theorem row : q.Domain r.selected → Proof r.selected L1.Clock.visit →
    a.Unit (r.qualified q) := unitRow

theorem window (p : Leaves) : Proof r.selected available := L1.visit p

theorem atHeight (p : Leaves) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) p.domain (E.Coded.decision _)
    p.forward p.reverse (row p.domain (window p)) p.trim
    (L1.wf p) (L1.inc p) (L1.inv p) (L1.top p)

/-- The zero clause is part of the fixed level. -/
theorem atBase : r.Base := by
  change Proof r.selected (.imp (Signs.level.inst (.num 0)) (I.Lines.valid Signs.truth).lift)
  apply Proof.intro
  have h : Proof (Signs.level.inst (.num 0) :: r.selected)
      ((I.Lines.valid Signs.truth).lift.lift.inst (.num 0)) :=
    (Proof.here (Signs.level.inst (.num 0)) r.selected).fst.mp (.refl (.num 0))
  rw [Chase.fixed] at h
  exact h

/-- The non-L1 data needed just for the implementation lower implication. -/
structure LowerInputs where
  d : I.Coordinates
  cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover))
  beginning : Proof (semanticCtx Signs.truth) (Block.beginBlock block)
  one : Proof (semanticCtx Signs.truth) (Block.openBinder block)
  endAt : Proof (semanticCtx Signs.truth) (Block.matrix block)
  logic : r.Logical
  mp : r.Apply
  gen : r.Generalize

theorem matrix (p : Leaves) (h : LowerInputs) : r.plan.Matrix :=
  r.readMatrix B.classify h.logic (L1.zf p) (atHeight p) (L1.down p) atBase h.mp h.gen
    (readBlock candidate extra block Signs.truth Signs.level h.beginning h.one h.endAt)

/-- Available to A4 without an upper tape or any proof conversion. -/
theorem lower (p : Leaves) (h : LowerInputs) : PA (.imp ltSentence I.reflection) :=
  r.plan.lower h.d (Stages.merge r.plan.schedule.batch h.cover)
    (F.Joint.zero candidate (groups test)) (F.Joint.move candidate (groups test))
    (tail candidate (groups test) (groupHistories candidate test))
    (matrix p h) (groupNames candidate test) (initial candidate (groups test))

/-- Supply exactly the fields of the existing endpoint. H5 already
proves upward internally, so there is no extra well-foundedness field. -/
def remaining (p : Leaves) (h : LowerInputs) (c : B.UpperInput)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    Remaining where
  c := c
  d := h.d
  cover := h.cover
  beginning := h.beginning
  one := h.one
  endAt := h.endAt
  logic := h.logic
  zf := L1.zf p
  domain := p.domain
  forward := p.forward
  reverse := p.reverse
  window := window p
  trim := p.trim
  inc := L1.inc p
  inv := L1.inv p
  top := L1.top p
  down := L1.down p
  mp := h.mp
  gen := h.gen
  hc := hc
  ic := ic

section Tests
example : Leaves → Proof r.context (.imp (I.Lines.table r.truth).zf (I.Lines.valid r.truth)) :=
  L1.zf
example : Leaves → Proof (a.represented :: r.qualified q) (r.level.inst I.Lines.Reading.height) :=
  L1.top
example : Leaves → Proof r.selected (G.Derivation.backward r.level) := L1.down
example : Leaves → Proof (r.qualified q) a.upward := L1.wf
example : Leaves → Proof (r.qualified q) a.preserves := L1.inc
example : Leaves → Proof (r.qualified q) a.invariant := L1.inv

example (p : Leaves) : Proof r.selected (r.level.inst (.num 0)) :=
  G.Derivation.descend r.level I.Lines.Reading.height (L1.down p) (atHeight p)

example (p : Leaves) : Proof r.context
    (.imp (I.Lines.table r.truth).instanceE (I.Lines.valid r.truth)) :=
  r.instanceE (atHeight p) (L1.down p) atBase

example (p : Leaves) (h : LowerInputs) : r.plan.Matrix :=
  L1.grouped candidate extra block Signs.truth Signs.level a p h.logic atBase h.mp h.gen
    h.beginning h.one h.endAt

example (p : Leaves) (h : LowerInputs) (c : B.UpperInput)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  endpoint (remaining p h c hc ic)

#check (lower : Leaves → LowerInputs → PA (.imp ltSentence I.reflection))
#check (endpoint : Remaining → Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms row
#print axioms window
#print axioms atHeight
#print axioms atBase
#print axioms matrix
#print axioms lower
#print axioms remaining
#print axioms endpoint
end Tests

end LTF.Endpoint.FromL1
