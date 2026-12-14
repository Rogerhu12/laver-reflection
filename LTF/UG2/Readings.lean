import LTF.UG2.CellReading

/-! G18. On the given carrier and table, the existence of all local
commuting squares is equivalent to the original left distributive law.
The proof of the forward implication is Distribution.derive. For the
reverse, use actual clean products, then construct one local square at a
time inside the rank level. -/
namespace LTF.UG2.Readings
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare clean)
open Descent (edge)
open Stage (mul elt triangle)
open Distribution (args equalityData readings)
open Relation (fresh)

set_option maxRecDepth 8192

private def data := conj (all 47 CellReading.available)
  (conj Distribution.typed (conj law deterministic))
private def common := [mul 44 45 48,mul 41 46 47,triangle,args,Stage.ld,data]

private def typedPair : Seq common (conj (elt 44) (elt 45)) := by
  have a : Seq common args := Seq.top.weak.weak.weak
  have b : Seq common triangle := Seq.top.weak.weak
  have s : Seq common data := Seq.top.weak.weak.weak.weak.weak
  have t := s.second.first
  have c : Seq common (imp (mul 41 42 44) (elt 44)) :=
    (t.spec.spec.mp (Seq.pair a.first a.second.first)).inst 44 (by decide +kernel)
  have d : Seq common (imp (conj (elt 41) (elt 43))
      (all 49 (imp (mul 41 43 49) (elt 49)))) := t.spec.inst 43 (by decide +kernel)
  have k : Seq common (imp (mul 41 43 45) (elt 45)) :=
    (d.mp (Seq.pair a.first a.second.second)).inst 45 (by decide +kernel)
  exact Seq.pair (c.mp b.first) (k.mp b.second.first)

private def compare : Seq common (conj (clean 47) (conj (clean 48) (eq 47 48))) := by
  have a : Seq common args := Seq.top.weak.weak.weak
  have b : Seq common triangle := Seq.top.weak.weak
  have l : Seq common Stage.ld := Seq.top.weak.weak.weak.weak
  have s : Seq common data := Seq.top.weak.weak.weak.weak.weak
  have r : Seq common (mul 44 45 47) :=
    (((l.spec.spec.spec.mp a).spec.spec.spec.mp b).spec.mp Seq.top.weak)
  have w : Seq common (imp (conj (elt 44) (elt 45))
      (all 112 (iff (mul 44 45 112) (acts 44 45 112)))) :=
    (s.second.second.first.inst 44 (by decide +kernel)).inst 45 (by decide +kernel)
  have y := w.mp typedPair
  have p : Seq common (iff (mul 44 45 47) (acts 44 45 47)) := y.inst 47 (by decide +kernel)
  have q : Seq common (iff (mul 44 45 48) (acts 44 45 48)) := y.inst 48 (by decide +kernel)
  have f : Seq common (imp (conj (elt 44) (elt 45)) (all 112 (all 113
      (imp (acts 44 45 112) (imp (acts 44 45 113) (eq 112 113)))))) :=
    (s.second.second.second.inst 44 (by decide +kernel)).inst 45 (by decide +kernel)
  have e : Seq common (imp (acts 44 45 47) (imp (acts 44 45 48) (eq 47 48))) :=
    ((f.mp typedPair).inst 47 (by decide +kernel)).inst 48 (by decide +kernel)
  have u := p.first.mp r
  have v := q.first.mp Seq.top
  exact Seq.pair u.first (Seq.pair v.first ((e.mp u).mp v))

private def matching : Rule (eq 47 48) (tests D Distribution.query) := by
  have h : Seq [eq 47 48] (eq 47 48) := Seq.top
  have a : Seq [cell 47,eq 47 48] (cell 48) :=
    eqMove h.weak (Seq.top : Seq [cell 47,eq 47 48] (cell 47)) (by decide +kernel)
  have b : Seq [cell 48,eq 47 48] (cell 47) := by
    apply Seq.raa (Seq.top.weak : Seq [neg (cell 47),cell 48,eq 47 48] (cell 48))
    exact eqMove h.weak.weak Seq.top (by decide +kernel)
  have w : Seq [eq 47 48] (imp (inSquare D) Distribution.query) :=
    (Seq.pair a.intro b.intro).weak.intro
  exact (Seq.gen 15 (Seq.gen 16 w (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def compound : Rule data (imp Stage.ld readings) := by
  have s : Seq common data := Seq.top.weak.weak.weak.weak.weak
  have m := (Seq.mp.liftTree matching).mp compare.second.second
  have q := (Seq.mp.liftTree CellReading.pointwise).mp (Seq.pair s.first.spec m)
  have d : Seq common equalityData := Seq.pair compare.first (Seq.pair compare.second.first q)
  have a := Seq.gen 48 d.intro (fresh (by decide +kernel))
  have b := Seq.gen 47 a.intro (fresh (by decide +kernel))
  have c := Seq.gen 46 b.intro (fresh (by decide +kernel))
  have e := Seq.gen 44 (Seq.gen 45 c (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have f := Seq.gen 43 e.intro (fresh (by decide +kernel))
  exact (Seq.gen 41 (Seq.gen 42 f (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.intro.proof

def equivalence : Rule (conj ready Stage.total) (iff Stage.ld readings) := by
  let s := conj ready Stage.total
  have h : Seq [s] s := Seq.top
  have c := (Seq.mp.liftTree CellReading.fromCarrier).mp h.first.first.first
  have r := Seq.gen 47 c (fresh (by decide +kernel))
  have t := ((Seq.mp.liftTree Distribution.outputs).mp h.second).second
  have d : Seq [s] data := Seq.pair r
    (Seq.pair t (Seq.pair h.first.first.second h.first.second.second))
  exact (Seq.pair ((Seq.mp.liftTree compound).mp d)
    ((Seq.mp.liftTree Distribution.derive).mp h.second)).intro.proof

def ofLD (t : Rule ready Stage.total) (l : Rule ready Stage.ld) : Rule ready readings := by
  have h : Seq [ready] ready := Seq.top
  have i := (Seq.mp.liftTree equivalence).mp (Seq.pair h ((Seq.mp.liftTree t).mp h))
  exact (i.first.mp ((Seq.mp.liftTree l).mp h)).intro.proof

end LTF.UG2.Readings
