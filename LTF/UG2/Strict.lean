import LTF.UG2.Product
import LTF.UG2.NoLoop
import LTF.UG2.Absorption

/-! A hypothetical right loop has a least height. At this particular
column the very same trace is represented by the lifted graph, with a
strictly smaller height. No simultaneous column family is required. -/
namespace LTF.UG2.Strict
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open Height (D K F segments clean inSquare cell tests describes lookup)
open Descent (edge H)
open Stage (elt mul)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def situation := conj Closure.origin (acts 3 41 3)
private def record := conj (clean 3) (describes D 3 K)
private def nextHeight := ex 2 (conj (mem 2 1) (edge H 3 2))

private def identify : Rule (conj situation Height.traceData) record := by
  let p := conj situation Height.traceData
  have h : Seq [p] p := Seq.top
  have o := h.first.first
  have r := (Seq.mp.liftTree Query.compare).mp (Seq.pair o.first.first.first.first.first
    (Seq.pair o.second.second.second h.second.first.second))
  have a := (Seq.mp.liftTree GuardedDrop.readImage.intro.proof).mp h.second
  have b := (Seq.mp.liftTree GuardedDrop.onDomain.intro.proof).mp h.second
  have t : Seq [inSquare D,p] (inSquare D) := Seq.top
  have u := GuardedDrop.chain (h.first.second.second.spec.spec.weak.mp t)
    (r.spec.spec.weak.mp t)
  have v := a.spec.spec.weak.mp t
  have w := GuardedDrop.chain (GuardedDrop.chain u (Seq.pair v.second v.first))
    (b.spec.spec.weak.mp t)
  have m := Seq.gen 15 (Seq.gen 16 w.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.pair h.first.second.first m).intro.proof

private def readBack : Seq [Product.evidence,situation] nextHeight := by
  let Γ := [Product.evidence,situation]
  have a : Seq Γ Product.evidence := Seq.top
  have b : Seq Γ situation := Seq.top.weak
  have iden := (Seq.mp.liftTree identify).mp (Seq.pair b a.first)
  have f : Seq Γ fibres := b.first.first.second.second.first
  let r := fun x => conj (mem x Height.pool) (conj (describes D 3 x) (edge x 27 2))
  have u : Seq Γ (iff (edge H 3 2) (conj (clean 3) (ex 111 (r 111)))) :=
    (f.inst 3 (by decide)).inst 2 (by decide)
  apply Seq.obtainEx a.second _ (fresh (by decide +kernel)) (by decide)
  let d := conj (edge K 27 2) (mem 2 1)
  have v : Seq (d::Γ) d := Seq.top
  have y : Seq (d::Γ) (r K) :=
    Seq.pair a.first.second.first.weak (Seq.pair iden.second.weak v.first)
  let n := all 111 (neg (r 111))
  have z : Seq (n::d::Γ) n := Seq.top
  have e := u.second.weak.mp (Seq.pair iden.first.weak (Seq.deny y.weak (z.inst K (by decide))))
  exact Seq.witness 2 (Seq.pair v.second e)

private def step : Rule situation nextHeight := by
  have h : Seq [situation] situation := Seq.top
  have r := (Seq.mp.liftTree Product.interpolateLower).mp h.first
  exact ((Height.unpack Closure.localNames readBack (by decide +kernel)).intro.mp r).intro.proof

def descent : Rule products NoLoop.descent := by
  let Γ := [mul 3 41 3,elt 41,Height.source,products]
  have h : Seq Γ products := Seq.top.weak.weak.weak
  have t : Seq Γ (elt 41) := Seq.top.weak
  have s : Seq Γ Height.source := Seq.top.weak.weak
  have d := ((((Seq.mp.liftTree NoLoop.step).mp h).mp s).mp t).mp Seq.top
  have u := ((Seq.mp.liftTree Segments.supply).mp h.first).spec.mp t
  have o : Seq (coords 41::Γ) Closure.origin :=
    Seq.pair h.first.weak (Seq.pair s.weak (Seq.pair t.weak Seq.top))
  have x := (Seq.mp.liftTree step).mp (Seq.pair o d.weak)
  have q := Seq.obtainEx u x (fresh (by decide +kernel)) (by decide)
  have p := Seq.gen 41 q.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 (Seq.gen 3 p.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

def noLoop : Rule ready NoCycles.one := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have b := (Seq.mp.liftTree Absorption.trans).mp c
  have d := (Seq.mp.liftTree descent).mp h.first
  have t := (Seq.mp.liftTree cover).mp c
  exact ((Seq.mp.liftTree NoLoop.derive).mp (Seq.pair b (Seq.pair t d))).intro.proof

end LTF.UG2.Strict
