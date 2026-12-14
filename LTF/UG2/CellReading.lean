import LTF.UG2.SquareLaws
import LTF.UG2.UnitRead

/-! G18. Given agreement of the two products at one pair, realize the
commuting square and all the local laws. The witnesses may vary with the
pair, as in Distribution.localTest. This direction uses no distributivity. -/
namespace LTF.UG2.CellReading
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge)
open Relation (fresh)
open SquareLaws (maps localEq closedPairs sameCells)

set_option maxRecDepth 8192

private def place {i : Nat} {p : Formula} {Γ : List Formula} (v : Nat)
    (h : Seq Γ (p.change i v)) (ok : p.allowed i v = true) : Seq Γ (ex i p) := by
  have z : Seq (all i (neg p)::Γ) (all i (neg p)) := Seq.top
  exact Seq.deny h.weak (z.inst v ok)

private def facts := conj (edge 77 78 78)
  (conj (edge 92 78 78) (conj (edge 92 78 78) (conj (edge 92 77 77) (edge 77 78 78))))
private def laws := conj (Lift.pairs.change 60 92)
  (conj (Lift.members.change 60 92) (Lift.functional.change 62 77))
private def side (out f : Nat) := conj (edge f 78 78)
  (conj (iff (cell out) (cell 78)) (conj (sameCells 78 78) (localEq f)))
private def packed := conj (conj facts laws) (conj (side 47 92) (side 48 77))
def target := Height.block Distribution.names Distribution.data

/-- Use the identity for F, the singleton graph for J and K, and its
single argument for all four corners and both comparisons. -/
private def fill : Rule packed target := by
  have h : Seq [packed] target := by
    apply place 92 _ (by decide +kernel)
    apply place 77 _ (by decide +kernel)
    apply place 77 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place D _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    apply place 78 _ (by decide +kernel)
    exact (Seq.top : Seq [packed] packed)
  exact h.intro.proof

private def same : Tree (sameCells 78 78) := by
  let t := cell 78
  have h : Seq [inSquare D] (iff t t) := Seq.pair (Seq.self t) (Seq.self t)
  exact .generalize 15 (.generalize 16 h.intro.proof)

private def datum := conj (conj maps closedPairs) (conj (inSquare D)
  (conj Distribution.query (conj Small.code Small.loop)))

private def assemble : Rule datum target := by
  have h : Seq [datum] datum := Seq.top
  have m := h.first.first
  have q := h.second.second.first
  have s := h.second.second.second.first
  have t := h.second.second.second.second
  have x : Seq [datum] (iff (edge 92 78 78) (conj (mem 78 D) (eq 78 78))) :=
    (m.inst 78 (by decide +kernel)).inst 78 (by decide +kernel)
  have j : Seq [datum] (iff (edge 92 77 77) (conj (mem 77 D) (eq 77 77))) :=
    (m.inst 77 (by decide +kernel)).inst 77 (by decide +kernel)
  have u := x.second.mp (Seq.pair s.first (Seq.ax (.refl 78)))
  have v := j.second.mp (Seq.pair t.first (Seq.ax (.refl 77)))
  have z : Seq [datum] facts :=
    Seq.pair t.second.first (Seq.pair u (Seq.pair u (Seq.pair v t.second.first)))
  have l : Seq [datum] laws := Seq.pair ((Seq.mp.liftTree SquareLaws.preserve).mp h.first)
    (Seq.pair ((Seq.mp.liftTree SquareLaws.member).mp m)
      ((Seq.mp.liftTree SquareLaws.functional).mp t.second.second))
  have a := (Seq.mp.liftTree SquareLaws.coherentId).mp (Seq.pair h.second.first m)
  have b := (Seq.mp.liftTree SquareLaws.coherentLoop).mp t.second.second
  have r : Seq [datum] (iff (cell 48) (cell 78)) :=
    Seq.pair (Seq.intro (s.second.first.weak.mp (q.second.weak.mp Seq.top)))
      (Seq.intro (q.first.weak.mp (s.second.second.weak.mp Seq.top)))
  have p : Seq [datum] (side 47 92) :=
    Seq.pair u (Seq.pair s.second (Seq.pair (Seq.mp.liftTree same) a))
  have n : Seq [datum] (side 48 77) :=
    Seq.pair t.second.first (Seq.pair r (Seq.pair (Seq.mp.liftTree same) b))
  exact ((Seq.mp.liftTree fill).mp (Seq.pair (Seq.pair z l) (Seq.pair p n))).intro.proof

def available := conj (conj maps closedPairs)
  (conj (tests D (ex 78 Small.code)) (all 78 (imp (mem 78 D) (ex 77 Small.loop))))
def fromCarrier : Rule carrierData available := by
  have h : Seq [carrierData] carrierData := Seq.top
  have r : Seq [carrierData] restricted := h.first.first.first
  have m : Seq [carrierData] maps := (Seq.mp.liftTree idExact).mp r.second.first
  have o := (Seq.mp.liftTree Square.orderedMem).mp r.first
  have a := (Seq.mp.liftTree Small.sampleAt).mp r.first
  have b := (Seq.mp.liftTree Small.makeLoop).mp r.first
  exact (Seq.pair (Seq.pair m o) (Seq.pair a b)).intro.proof

def pointwise : Rule (conj available (tests D Distribution.query)) Distribution.localTest := by
  let src := conj available (tests D Distribution.query)
  have d : Seq [inSquare D,src] target := by
    have h : Seq [inSquare D,src] src := Seq.top.weak
    have w : Seq [inSquare D,src] (inSquare D) := Seq.top
    have q := h.second.spec.spec.mp w
    have c := h.first.second.first.spec.spec.mp w
    have b := h.first.second.second.spec
    apply Seq.obtainEx c _ (fresh (by decide +kernel)) (by decide +kernel)
    have u : Seq [Small.code,inSquare D,src] Small.code := Seq.top
    apply Seq.obtainEx (b.weak.mp u.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (Seq.mp.liftTree assemble).mp (Seq.pair h.first.first.weak.weak
      (Seq.pair w.weak.weak (Seq.pair q.weak.weak (Seq.pair u.weak Seq.top))))
  exact (Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG2.CellReading
