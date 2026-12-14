import LTF.LI.Criterion
import LTF.LI.Representation
import LTF.LT3.Binding
import Lean

/-! R01, R02, R04 and the actual H5 inclusion are closed independently
of any T or D leaf. The original sufficient condition R03 has an exact
arithmetic test in Criterion. Its conditional proofs below exhibit the
incompatibility of the indicated H5 inputs. No such proof enters inc
or the construction of the height sequent.

In particular an implementation of T09 or W04 that takes R03 cannot
supply the input for a proof of R03. The order adapter is retained
only as a check of the original interface. -/
namespace LTF.LI
open Laver.Arith LTF.A.Model
open LTF.Endpoint (a q r)
open LTF.D.Internal.Supply (hide)
open LTF.L1

set_option maxRecDepth 4096

/-- The exact D07 consumer. This calls the independent inclusion and
uses no transitive cover or T witness package. -/
theorem atHeight (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (top : r.Top q a) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) trimAt Endpoint.upward inc invariantAt top

/-- A separate diagnostic under the two D leaves, with the actual
checked code at the original suffix. No order or window is used here.
D02 gives the negation of D07 on this particular H5 interpretation. -/
theorem cover (align : Proof (Back.current r) Back.equation)
    (level : Proof r.selected (r.level.inst I.Lines.Reading.height)) :
    Proof (r.qualified q) (Rows.cover a) :=
  Proof.reductio (q := r.level.inst I.Lines.Reading.height)
    ((level.more q.law).more _) (((LT3.noHigh align).more q.law).more _)

/-- Check the old four-input consumer separately. -/
theorem viaRows (align : Proof (Back.current r) Back.equation)
    (level : Proof r.selected (r.level.inst I.Lines.Reading.height)) : a.Inclusion Q :=
  Rows.inc a high low (cover align level) cut

section Audit
#check (high : Proof (r.qualified q) (Rows.high a))
#check (low : Proof (r.qualified q) (Rows.low a))
#check (cut : Proof (r.qualified q) (Rows.cut a))
#check (coverTest [] : Proof [] (.iff (Rows.cover a) test))
#check (coverOnVisit Q : Proof Q (.imp outsideVisit (.iff (Rows.cover a) (.neg positivePath))))
#check (coverWithoutMarker Q : Proof Q (.imp (.neg positivePath) (Rows.cover a)))
#check (wf : Proof (r.qualified q) a.upward)
#check (preserves [] : Proof [] a.preserves)
#check (Endpoint.Remaining.inc : Endpoint.Remaining → Proof (r.qualified q) a.preserves)
#check (inc : Proof (r.qualified q) a.preserves)

example (u : a.Unit Q) {P : Form 14} (choose : Proof R (hide 8 6 P))
    (order : Proof (P :: Top.raised R 6) (Top.ordered a)) :
    Proof (r.qualified q) (Rows.cover a) := coverOfOrder u choose order

example (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (trim : a.Trim Q) (inv : a.Invariant Q) (top : r.Top q a) :
    Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) trim Endpoint.upward inc inv top

example (align : Proof (Back.current r) Back.equation)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected Endpoint.available)
    (top : r.Top q a) : Proof (r.qualified q) (Rows.cover a) :=
  cover align (atHeight domain forward reverse window top)

#print axioms high
#print axioms low
#print axioms coverTest
#print axioms obstruction
#print axioms coverOfOrder
#print axioms atHeight
#print axioms cover
#print axioms coverOfConstruction
#print axioms cut
#print axioms viaRows
#print axioms wf
#print axioms inc
end Audit

open Lean in
run_cmd do
  let checked := #[``LTF.LI.high, ``LTF.LI.low, ``LTF.LI.coverTest, ``LTF.LI.cut,
    ``LTF.LI.coverOnVisit, ``LTF.LI.coverWithoutMarker,
    ``LTF.LI.recode, ``LTF.LI.notClosed, ``LTF.LI.criterion, ``LTF.LI.coverOfOrder,
    ``LTF.LI.coverOfConstruction, ``LTF.LI.obstruction, ``LTF.LI.represented,
    ``LTF.LI.preserves, ``LTF.LI.inc, ``LTF.LI.atHeight, ``LTF.LI.wf,
    ``LTF.LI.cover, ``LTF.LI.viaRows]
  for decl in checked do
    for ax in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"LI checked the axiom dependencies of {checked.size} declarations"
end LTF.LI
