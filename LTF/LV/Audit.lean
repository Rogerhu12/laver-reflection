import LTF.Endpoint.Remaining
import LTF.LV.Invariant

/-! Check each LV conclusion and feed the closed result to the H5 consumer.
The other inputs to the height step are exactly its sibling obligations. -/
namespace LTF.LV
open Laver.Arith LTF.Endpoint

example : q = E.Coded.restriction := rfl
example : a.edge = edge := rfl
example : a.upper = Raw.well edge := rfl
example : a.sim = Raw.sim edge := rfl
example : r = F.Joint.Decode.reading candidate (F.Joint.Decode.linked extra block)
    Signs.truth Signs.level := rfl

#check (closed : Proof (r.qualified q) (L1.Rows.closed a))
#check (mirror : Proof (r.qualified q) (L1.Rows.mirror a))
#check (compose : Proof (r.qualified q) (L1.Rows.compose a))
#check (matchEdge : Proof (r.qualified q) (L1.Rows.matchEdge a))
#check (rawMatching a.edge (r.qualified q) : Proof (r.qualified q) (bothWays a.edge))
#check (Remaining.inv : Remaining → Proof (r.qualified q) a.invariant)
#check (LTF.LV.inv : Proof (r.qualified q) a.invariant)

example (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (window : Proof r.selected available)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (top : r.Top q a) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (unitRow domain window) trim upward inc LTF.LV.inv top

#print axioms rawMatching
#print axioms commonBot
#print axioms emptyBot
#print axioms universalUpper
#print axioms noSim
#print axioms noMember
#print axioms closed
#print axioms mirror
#print axioms compose
#print axioms matchEdge
#print axioms LTF.LV.inv

end LTF.LV
