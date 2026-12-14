import LTF.G.RestrictionCriterion
import LTF.Endpoint.Remaining
import LTF.L1.Fixed

/-! G3 handoff for G01 at the H5 data.

* `row` takes E01 and W04 at the selected line. The latter has exactly
  the type `Proof r.selected L1.Clock.visit`. The copy is the unrestricted
  graph at m+2 and the target height is m+3.
* `recordAt` works for every E descriptor of the trial.
  `common` uses E.make and `certificateAt` gives the H5 conjunction.
  The trial length in `selected` is the successor of the index in slot 4.
* `necessary` checks that any successful construction of this very row
  on an E descriptor pays both time bounds whenever a path exists.
* `atHeight` uses H5's upward closure and still needs E's forward and
  reverse comparisons, trimming, inclusion, invariance and the top
  interpretation for these same levels. It makes no claim of a closed
  derivation of the reflection equivalence. -/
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

/-- The H5 row on the E descriptor forces an actual successful
answer as soon as the orbit has any output. No E law is assumed. -/
theorem rowCriterion (Γ : Context 8) :
    Proof Γ (.all (.imp q.record
      (.iff Endpoint.row (.imp hasPath.lift Endpoint.found)))) :=
  criterion a.lower a.upper a.sim outside Γ

/-- Even if only the record and its row equation are retained,
a nonempty orbit requires both L1 budget inequalities. -/
theorem necessary (Γ : Context 8) :
    Proof Γ (.imp (.ex (.and q.record Endpoint.row)) (.imp hasPath L1.Clock.budget)) := by
  apply Proof.intro
  apply Proof.intro
  apply L1.Clock.necessary
  apply I.consequence
  intro M _ _ ρ ctx
  have hp : A.Model.sat ρ hasPath := ctx _ (.head _)
  have h : A.Model.sat ρ (.ex (.and q.record Endpoint.row)) := ctx _ (.tail _ (.head _))
  obtain ⟨Z,t⟩ := (A.Model.sat_ex ..).mp h
  obtain ⟨hz,row⟩ := (A.Model.sat_and ..).mp t
  have success := (fullRowTest a.lower a.upper a.sim outside ρ Z hz).mp row hp
  obtain ⟨k,hk⟩ := (A.Model.sat_ex ..).mp success
  exact (A.Model.sat_ex ρ permitted).mpr
    ⟨k,(I.sat_skip ρ Z k permitted).mp ((A.Model.sat_and ..).mp hk).1⟩

/-- Use the selected prefix and m from this same context. -/
theorem selectedMinimum :
    Proof r.selected (.imp (.ex (.and q.record Endpoint.row)) (.imp hasPath L1.Clock.minimum)) := by
  apply I.consequence
  intro M _ _ ρ ctx h path
  have budget := A.Model.soundCtx (necessary r.selected) ρ ctx h path
  have clock := ((A.Model.sat_iff ..).mp
    (A.Model.soundCtx (L1.Clock.precise r.selected) ρ ctx)).mpr budget
  exact ((A.Model.sat_iff ..).mp
    (A.Model.soundCtx (L1.Clock.criterion r) ρ ctx)).mp clock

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

/-- Exercise the L1 consumer with the G3 proof in its row field. -/
theorem throughL1 (o : L1.Fixed.Obligations) :
    Proof r.selected (r.level.inst Reading.height) := by
  let p : L1.Leaves r q a := { L1.Fixed.leaves o with row := row }
  exact L1.selected rfl p

#check throughL1
#print axioms throughL1
#check selectedMinimum
#print axioms selectedMinimum
#check (row : q.Domain r.selected → Proof r.selected L1.Clock.visit → a.Unit (r.qualified q))
#check rowCriterion
#check necessary
#print axioms rowCriterion
#print axioms necessary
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
