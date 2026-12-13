import LTF.C.GeometryOrbit

/-! One internal iteration construction for the two orientations of
multiplication. The edge relation r is fixed throughout a construction. -/
namespace LTF.C.Hilbert.C2.Geometry.Iteration
open Formula
open Descent (edge)
open Stage (elt)
def first (i x : Nat) := conj (vacuous i) (eq x Stage.g)
def step (q r i x : Nat) := ex 101 (ex 102 (conj (succAt 101 i)
  (conj (edge q 101 102) (edge r 102 x))))
def unfoldAt (q r : Nat) := all 103 (all 104 (imp (edge q 103 104)
  (imp (neg (first 103 104)) (step q r 103 104))))
def baseAt (q : Nat) := all 4 (imp (vacuous 4) (edge q 4 Stage.g))
def backAt (q r : Nat) := all 4 (all 5 (imp (succAt 4 5)
  (all 15 (imp (edge q 5 15) (ex 13 (conj (edge q 4 13) (edge r 13 15)))))))
def forwardAt (q r : Nat) := all 4 (all 5 (imp (succAt 4 5)
  (all 13 (imp (edge q 4 13) (all 15 (imp (edge r 13 15) (edge q 5 15)))))))
def uniqueAt (r : Nat) := all 13 (imp (elt 13)
  (all 14 (all 15 (imp (edge r 13 14) (imp (edge r 13 15) (eq 14 15))))))
def rangeAt (q : Nat) := all 0 (all 3 (imp (edge q 0 3)
  (conj Statement.inductiveAtZero (elt 3))))
def entireAt (r : Nat) := all 13 (imp (elt 13) (ex 15 (edge r 13 15)))
def onAt (r : Nat) := all 13 (imp (elt 13) (all 15 (imp (edge r 13 15) (elt 15))))
def functionAt (r : Nat) := conj (entireAt r) (conj (onAt r) (uniqueAt r))
end LTF.C.Hilbert.C2.Geometry.Iteration
