import LTF.E.QualificationPA
import LTF.I.Integration
import LTF.Integration.Readback
import Lean

/-! Checks at the restriction consumer. All comparisons use the same trial
and its actual record. Existence of a time in the window is separate. -/
namespace LTF.E.Coded.PAQuery
open Laver.Arith (Proof Form Context)
open LTF.I
open LTF.A.Model
open LTF.F.Internal
open LTF.F.Joint.Decode (groups linked reading)

set_option maxRecDepth 4096

/-- Even outside the selected context, two descriptors for the same trial
must agree. Slot 1 is the first record, slot 0 the second. -/
theorem uniqueRecord :
    Proof ([] : Context 8) (.all (.all (.imp
      (.and restriction.record.lift (skip restriction.record)) (.eq (.var 1) (.var 0))))) := by
  apply consequence
  intro M _ _ ρ _ z w h
  obtain ⟨hz,hw⟩ := (sat_and ..).mp h
  obtain ⟨d,e,ez⟩ := (sat_record ρ z).mp ((sat_lift (ext z ρ) w record).mp hz)
  have ew := (fixed ρ e w).mp ((I.sat_skip ρ z w record).mp hw)
  exact ez.trans ew.symm

/-- Cut the gate and timing lemmas out of the actual query sequent.
Only the selected context, the record and the original scope remain. -/
theorem readings (r : Lines.Reading) :
    Proof (restriction.queryCtx r.selected) (.iff restriction.read restriction.guard) := by
  let result := Form.iff restriction.read restriction.guard
  have ready : Proof (restriction.ready r.selected) result :=
    restriction.compare (decision r.selected) (proveForward r) (proveReverse r)
  have timed : Proof (restriction.timed r.selected) result :=
    (Proof.intro ready).mp (proveDomain r)
  exact (Proof.intro timed).mp (time r.selected)

/-- Give the replies to a consumer that already has the record in hand.
There is no need to choose a new record after seeing a query. -/
theorem repliesFor (r : Lines.Reading) :
    Proof r.selected (.all (.imp restriction.record
      (.all (.all (.all (.imp (Query.insertRecord restriction.scope)
        (.iff restriction.read restriction.guard))))))) :=
  .gen (.intro (.gen (.gen (.gen (.intro (readings r))))))

/-- The six restriction arguments of the adjacent-level consumer.
The level hypotheses are unchanged. -/
theorem topOfRestriction (r : Lines.Reading) (a : Levels)
    (unit : a.Unit (r.qualified restriction)) (trim : a.Trim (r.qualified restriction))
    (wf : a.WellFounded (r.qualified restriction)) (inc : a.Inclusion (r.qualified restriction))
    (inv : a.Invariant (r.qualified restriction)) (top : r.Top restriction a) :
    Proof r.selected (r.level.inst Lines.Reading.height) :=
  r.topOfRecord restriction a (make r) (time _) (proveDomain r) (decision _)
    (proveForward r) (proveReverse r) unit trim wf inc inv top

section Grouped
-- Abstract precisely the four definitions on the endpoint branch that
-- are absent from the base. Keep the actual grouped schedule and test.
variable (extra : Form 8) (block : Block.Data) (truth : Form 7) (level : Form 9)

private def grouped : Lines.Reading :=
  let test := linked extra block
  let candidate : Form 5 :=
    .and (.and I.datum.trial (.neg I.datum.hit)) (Valuation.allNames (groups test))
  reading candidate test truth level

example : restriction.Domain (grouped extra block truth level).selected :=
  proveDomain (grouped extra block truth level)
example : restriction.Forward (grouped extra block truth level).selected :=
  proveForward (grouped extra block truth level)
example : restriction.Reverse (grouped extra block truth level).selected :=
  proveReverse (grouped extra block truth level)
example : Proof (grouped extra block truth level).selected restriction.law :=
  law (grouped extra block truth level)
end Grouped

#check (proveDomain : ∀ r : Lines.Reading, restriction.Domain r.selected)
#check (proveForward : ∀ r : Lines.Reading, restriction.Forward r.selected)
#check (proveReverse : ∀ r : Lines.Reading, restriction.Reverse r.selected)
#check (law : ∀ r : Lines.Reading, Proof r.selected restriction.law)
#print axioms readings
#print axioms uniqueRecord
#print axioms repliesFor
#print axioms topOfRestriction

open Lean in
run_cmd do
  for decl in [``proveDomain, ``proveForward, ``proveReverse, ``law, ``readings, ``uniqueRecord,
      ``repliesFor, ``topOfRestriction] do
    for axName in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
        throwError "Unexpected axiom {axName} via {decl}"

end LTF.E.Coded.PAQuery
