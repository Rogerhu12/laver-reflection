import LTF.UG3.LocalTests

/-! The four general absolute graph sequents supplied by the G06
calculation in UG1. All coordinates and binders of the inputs are
those of AbsolutePair, AbsoluteLookup, AbsoluteMaps and AbsoluteTuple. -/
namespace LTF.UG3.Inward
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel)
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
set_option maxRecDepth 8192

def twoPoints (r x y : Nat) := conj (mem x r) (mem y r)
def coordinateTest (r : Nat) (p : Formula) (x y : Nat) :=
  conj (imp p (conj (twoPoints r x y) (rel r p)))
    (imp (twoPoints r x y) (imp (rel r p) p))
def pairsAt (r : Nat) := all 63 (all 64 (all 65 (imp (mem 63 r)
  (coordinateTest r (op 63 64 65) 64 65))))
def entriesAt (r : Nat) := all 63 (all 64 (all 65 (imp (mem 63 r)
  (coordinateTest r (query 63 64 65) 64 65))))
def mapsAt (r : Nat) := all 60 (all 61 (all 62 (imp (mem 60 r) (imp (mem 61 r)
  (sameIn r (maps 60 61 62))))))
def tupleTest (r n v s : Nat) := imp (Envelope.allCuts r) (imp (mem n r)
  (imp (mem v r) (imp (maps s n v) (mem s r))))
def tuplesAt (r : Nat) := all 51 (all 54 (all 52 (tupleTest r 51 54 52)))

structure RankInputs where
  pairs : Rule (Endpoint.trans 30) (pairsAt 30)
  entries : Rule (Endpoint.trans 30) (entriesAt 30)
  mapsAbs : Rule (Endpoint.trans 30) (mapsAt 30)
  tupleIn : Tree (all 31 (tuplesAt 31))

def RankInputs.pairs200 (u : RankInputs) : Rule (Endpoint.trans 200) (pairsAt 200) := by
  have t := Seq.mp.liftTree (Δ:=[]) (.generalize 30 u.pairs)
  exact (t.inst 200 (by decide)).proof
def RankInputs.entries200 (u : RankInputs) : Rule (Endpoint.trans 200) (entriesAt 200) := by
  have t := Seq.mp.liftTree (Δ:=[]) (.generalize 30 u.entries)
  exact (t.inst 200 (by decide)).proof
def RankInputs.maps200 (u : RankInputs) : Rule (Endpoint.trans 200) (mapsAt 200) := by
  have t := Seq.mp.liftTree (Δ:=[]) (.generalize 30 u.mapsAbs)
  exact (t.inst 200 (by decide)).proof
def RankInputs.tuples200 (u : RankInputs) : Tree (tuplesAt 200) := by
  have t := Seq.mp.liftTree (Δ:=[]) u.tupleIn
  exact (t.inst 200 (by decide)).proof

end LTF.UG3.Inward
