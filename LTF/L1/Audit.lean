import LTF.L1.Fixed

/-! Verify both the types of the six outputs and their argument order
at the actual PA consumers. No independent target is declared. -/
namespace LTF.L1.Audit
open Laver.Arith
open LTF.I.Lines (Reading)
open LTF.I (Query Levels)
open LTF.E.Coded (restriction)
open LTF.F
open LTF.F.Internal
open LTF.F.Joint.Decode (reading linked semanticCtx)

variable (r : Reading) (q : Query 8) (a : Levels)

example : Leaves r q a → r.ZF := L1.zf
example : Leaves r q a → r.Top q a := L1.top
example : Leaves r q a → r.Back := L1.down
example : Leaves r q a → a.WellFounded (r.qualified q) := L1.wf
example : Leaves r q a → a.Inclusion (r.qualified q) := L1.inc
example : Leaves r q a → a.Invariant (r.qualified q) := L1.inv

example : Proof r.selected I.Trial.atTriple.lift.lift.lift :=
  G.UnitPA.Coded.selected_trial r

example (ρ : Env 8) (h : Holds ρ r.selected) : restriction.law.eval ρ :=
  E.Coded.standard r ρ h

example : Proof r.selected (.iff (.ex Clock.clock)
    (.and (.neg (.lt Clock.trialLength (.num 323)))
      (.neg (.lt Clock.trialLength (.add (.var 0) (.num 322)))))) :=
  Clock.criterion r

example : restriction.Make r.selected := E.Coded.make r
example : restriction.Time r.selected := E.Coded.time _
example : restriction.Decision r.selected := E.Coded.decision _
example : restriction.Domain r.selected → restriction.Forward r.selected →
    restriction.Reverse r.selected → Proof r.selected restriction.law :=
  E.Coded.qualify r

theorem consume (h : Leaves r restriction a)
    (logic : r.Logical) (base : r.Base) (mp : r.Apply) (gen : r.Generalize)
    (read : r.Read) : r.plan.Matrix := by
  have atHeight : Proof r.selected (r.level.inst Reading.height) :=
    r.topOfRecord restriction a (E.Coded.make r) (E.Coded.time _) h.domain
      (E.Coded.decision _) h.forward h.reverse (h.row h.domain (L1.visit h)) h.trim
      (L1.wf h) (L1.inc h) (L1.inv h) (L1.top h)
  exact r.readMatrix B.classify logic (L1.zf h) atHeight (L1.down h) base mp gen read

example (item : Form 5) (test : Form 8) (D : Block.Data) (s : Form 7) (l : Form 9) :
    let g := reading item (linked test D) s l
    Leaves g restriction a → g.Logical → g.Base → g.Apply → g.Generalize →
    Proof (semanticCtx s) (Block.beginBlock D) →
    Proof (semanticCtx s) (Block.openBinder D) →
    Proof (semanticCtx s) (Block.matrix D) → g.plan.Matrix :=
  L1.grouped item test D s l a

#check Clock.commonLength
#check Clock.distinctQuery
#check Clock.selectedCount
#check Clock.selectedLength
#check Clock.heightBound
#check Clock.suffixBound
#check Clock.precise
#check Clock.necessary
#check ZFStep.exclude
#check ZFStep.trace
#check ZFStep.fromLiteral
#check ZFStep.fromBody
#check ZFStep.closeCase
#check Rows.wf
#check Rows.inc
#check Rows.inv
#check Top.elementaryPart
#check Top.criticalPart
#check Top.realize
#check Back.hasConclusion
#check Back.exclude
#check Back.fromTicket
#check Back.align
#check Back.below
#check L1.selected
#check L1.atZero
#check L1.instanceLine
#check consume
#check L1.grouped
#print axioms Clock.distinctQuery
#print axioms Clock.selectedLength
#print axioms Clock.heightBound
#print axioms Clock.suffixBound
#print axioms Clock.precise
#print axioms Clock.criterion
#print axioms Clock.necessary
#print axioms ZFStep.zf
#print axioms Rows.wf
#print axioms Rows.inc
#print axioms Rows.inv
#print axioms Top.top
#print axioms Back.fromTicket
#print axioms Back.align
#print axioms Back.down
#print axioms L1.atZero
#print axioms L1.instanceLine
#print axioms consume
#print axioms L1.grouped

end LTF.L1.Audit

namespace LTF.L1.AuditFixed
open Laver.Arith
open LTF.I.Lines (Reading)
open LTF.E.Coded (restriction)
open LTF.F.Internal
open LTF.F.Joint.Decode (reading linked semanticCtx)

open LTF.Endpoint (r q a)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

example : r = reading Endpoint.candidate (linked Endpoint.extra Endpoint.block)
    Endpoint.Signs.truth Endpoint.Signs.level := rfl
example : q = restriction := rfl
example : Clock.visit = Endpoint.available := Fixed.visitEq
example : Proof r.selected Endpoint.available → Proof r.selected Clock.minimum := Fixed.bounds

example : a.WellFounded (r.qualified q) := Fixed.wf

variable (o : Fixed.Obligations)
include o

example : r.ZF := L1.zf (Fixed.leaves o)
example : r.Top q a := L1.top (Fixed.leaves o)
example : r.Back := L1.down (Fixed.leaves o)
example : a.Inclusion (r.qualified q) := L1.inc (Fixed.leaves o)
example : a.Invariant (r.qualified q) := L1.inv (Fixed.leaves o)

example : Proof (r.qualified q) Endpoint.certificate := Fixed.record o
example : Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) o.domain
    (E.Coded.decision _) o.forward o.reverse (Endpoint.unitRow o.domain (Fixed.available o))
    o.trim Fixed.wf (L1.inc (Fixed.leaves o)) (L1.inv (Fixed.leaves o)) (L1.top (Fixed.leaves o))

/-- The result goes directly to H5's sole public endpoint. -/
example (c : B.UpperInput) (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (b : Proof (semanticCtx Endpoint.Signs.truth) (Block.beginBlock Endpoint.block))
    (u : Proof (semanticCtx Endpoint.Signs.truth) (Block.openBinder Endpoint.block))
    (m : Proof (semanticCtx Endpoint.Signs.truth) (Block.matrix Endpoint.block))
    (l : r.Logical) (mp : r.Apply) (g : r.Generalize)
    (hc : Recode independent implementation) (ic : Recode implementation independent) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Endpoint.endpoint (Fixed.fill o c d cover b u m l mp g hc ic)

#check Fixed.fill
#print axioms Fixed.bounds
#print axioms Fixed.upper
#print axioms Fixed.matching
#print axioms Fixed.exterior
#print axioms Fixed.record
#print axioms Fixed.selected
#print axioms Fixed.fill

end LTF.L1.AuditFixed
