import LTF.G.RestrictionHistory
import LTF.Endpoint.Remaining
import LTF.L1.Clock

/-! The exact H5 consumer. Only the unrestricted graph is used here.
The visit is a PA hypothesis at the same selected suffix. -/
namespace LTF.G.Restriction.H5
open Laver.Arith
open LTF.Endpoint (r q a outside)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

example : q = E.Coded.restriction := rfl
example : q.len = Laver.Arith.next (.var 4) := rfl
example : L1.Clock.visit = available := rfl
example : available = Endpoint.available := rfl
example : a = fullLevels a.lower a.upper a.sim outside := rfl
example : a.copy = original.copy := rfl
example : rowEq a = Endpoint.row := rfl
example : found = Endpoint.found := rfl

variable (domain : q.Domain r.selected) (window : Proof r.selected L1.Clock.visit)

include domain window in
theorem recordAt : Proof (r.qualified q) (.all (.imp q.record (history a))) :=
  everyHistory domain window
    (full_record domain a.lower a.upper a.sim outside window)

include domain window in
theorem common : Proof (r.qualified q) (witnessed a) :=
  fromMake ((E.Coded.make r).more q.law) (recordAt domain window)

include domain window in
theorem row : a.Unit (r.qualified q) := image (common domain window)

/- Recover H5's four conjuncts from the same witness, without a
second use of the comparison law or an independent time choice. -/
include domain window in
theorem certificateAt : Proof (r.qualified q) Endpoint.certificate := by
  apply Proof.exE (common domain window)
  have h := Proof.here (.and q.record (history a)) (raiseCtx (r.qualified q))
  have keep : Proof (.and q.record (history a) :: raiseCtx (r.qualified q))
      (.and q.record (.and Endpoint.replies (.and Endpoint.found Endpoint.row))) :=
    .pair h.fst (.pair h.snd.fst (.pair h.snd.snd.fst h.snd.snd.snd.fst))
  exact D.Internal.repack keep

/- Discharge the law and retain the selected trial, its actual
length, and every in-scope input check and answer in one PA proof. -/
include domain window in
theorem selected (forward : q.Forward r.selected) (reverse : q.Reverse r.selected) :
    Proof r.selected (.and I.Trial.atTriple.lift.lift.lift
      (.and (.eq q.len (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6)))))
        (witnessed a))) :=
  .pair (UnitPA.Coded.selected_trial r) (.pair Endpoint.trialLength
    ((Proof.intro (common domain window)).mp (E.Coded.qualify r domain forward reverse)))

/- Only the remaining sequents for these very levels are arguments.
The well-foundedness step is H5's own predecessor lemma. -/
include domain window in
theorem atHeight (forward : q.Forward r.selected) (reverse : q.Reverse r.selected)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) (finish : r.Top q a) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (row domain window) trim Endpoint.upward inc inv finish

example (p : Endpoint.Remaining) : Proof r.selected (r.level.inst Reading.height) :=
  atHeight p.domain p.window p.forward p.reverse p.trim p.inc p.inv p.top

example (p : Endpoint.Remaining) : Proof r.selected (r.level.inst Reading.height) :=
  full_top r a.lower a.upper a.sim outside p.domain p.forward p.reverse p.window
    p.trim Endpoint.upward p.inc p.inv p.top

#check (row : q.Domain r.selected → Proof r.selected L1.Clock.visit → a.Unit (r.qualified q))
#check recordAt
#check selected
#check certificateAt
#check atHeight
#print axioms recordAt
#print axioms common
#print axioms row
#print axioms certificateAt
#print axioms selected
#print axioms atHeight

end LTF.G.Restriction.H5
