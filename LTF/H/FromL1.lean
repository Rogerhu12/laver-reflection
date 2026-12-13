import LTF.L1.Fixed
import LTF.H.OldRows

/-!
H5 consumes [L1](../L1/Assembly.lean) at the fixed r, q and a.

* The record predates the query and is shared by both arguments.
  The timing hypothesis includes the domain of the zero cells.
* The six PA deductions go to topOfRecord and readMatrix. They use
  the linked test for the same three block sequents and the same plan.
* The implementation lower implication can be used without proof
  conversions or the upper proof. The independent conclusion still
  requires both proof conversions and the checked pure ZF input.
* OldRows.reflectUpper derives one half of inclusion from the image
  row and intersections. OldRows.low supplies R02 subject to retain.
  This local predecessor condition remains open. It is never inferred
  from a clock bound or from closure of the upper well-founded part.
-/
namespace LTF.Endpoint.FromL1
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (groups groupNames groupHistories tail initial readBlock semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

abbrev Leaves := L1.Leaves r q a

/-- R02 at the inclusion consumer. The upper test is furnished by L1.
The image row uses the actual domain and window from H5. -/
theorem inclusion (domain : q.Domain r.selected) (window : Proof r.selected available)
    (hull : Proof (r.qualified q) (L1.Rows.cover a))
    (cut : Proof (r.qualified q) (L1.Rows.cut a))
    (keep : Proof (r.qualified q) OldRows.retain) : a.Inclusion (r.qualified q) :=
  L1.Rows.inc a L1.Fixed.upper (OldRows.low domain window cut keep) hull cut

theorem atHeight (p : Leaves) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) p.domain (E.Coded.decision _)
    p.forward p.reverse (unitRow p.domain (L1.visit p)) p.trim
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

/-- Use the specialization furnished by L1. No second copy of the
fields from E or of the six deductions is required. -/
def remaining (o : L1.Fixed.Obligations) (h : LowerInputs) (c : B.UpperInput)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    Remaining :=
  L1.Fixed.fill o c h.d h.cover h.beginning h.one h.endAt h.logic h.mp h.gen hc ic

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

example (o : L1.Fixed.Obligations) (h : LowerInputs) :
    PA (.imp ltSentence I.reflection) :=
  lower (L1.Fixed.leaves o) h

example (o : L1.Fixed.Obligations) (h : LowerInputs) (c : B.UpperInput)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  endpoint (remaining o h c hc ic)

#check (lower : Leaves → LowerInputs → PA (.imp ltSentence I.reflection))
#check (endpoint : Remaining → Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms L1.zf
#print axioms L1.top
#print axioms L1.down
#print axioms L1.wf
#print axioms L1.inc
#print axioms L1.inv
#print axioms inclusion
#print axioms atHeight
#print axioms atBase
#print axioms matrix
#print axioms lower
#print axioms remaining
#print axioms endpoint
end Tests

end LTF.Endpoint.FromL1
