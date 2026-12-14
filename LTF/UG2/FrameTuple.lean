import LTF.UG2.RegularMap
import LTF.UG2.TupleTransport

/-! Interface between an eligible representative and the four entries
used by the fixed-formula comparison. Each source-domain guard follows
from its graph entry. -/
namespace LTF.UG2.FrameTuple
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (valid)
open Descent (edge)
open EntryCanon (query)
open Height (D)
set_option maxRecDepth 16384

def test :=
  (((conj TupleTransport.domain TupleTransport.edges).change 5 73).change 3 D).change 4 107

def data := conj (edge 73 510 610) (conj (edge 73 511 611)
  (conj (edge 73 512 612) (edge 73 513 613)))

def elementary : Rule (valid 73 106)
    (((OpenB.elementary.change 5 73).change 3 D).change 4 107) :=
  RegularMap.elementary

private def readGraph : Tree (all 21 (all 22 (iff (query 73 21 22) (edge 73 21 22)))) := by
  have w : Seq [] (all 20 (all 21 (all 22 (iff (query 20 21 22) (edge 20 21 22))))) :=
    ⟨Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))⟩
  exact (w.inst 73 (by decide +kernel)).proof

def graph : Rule (valid 73 106) (imp data test) := by
  let Γ := [data,valid 73 106]
  have r : Seq Γ data := Seq.top
  have v : Seq Γ (valid 73 106) := Seq.top.weak
  have t := (Seq.mp.liftTree RegularMap.typed).mp v
  have m0 : Seq Γ (imp (edge 73 510 610) (conj (mem 510 D) (mem 610 107))) :=
    (t.inst 510 (by decide +kernel)).inst 610 (by decide +kernel)
  have q0 : Seq Γ (iff (query 73 510 610) (edge 73 510 610)) :=
    ((Seq.mp.liftTree readGraph).inst 510 (by decide +kernel)).inst 610 (by decide +kernel)
  have d0 := (m0.mp r.first).first
  have e0 := q0.second.mp r.first
  have m1 : Seq Γ (imp (edge 73 511 611) (conj (mem 511 D) (mem 611 107))) :=
    (t.inst 511 (by decide +kernel)).inst 611 (by decide +kernel)
  have q1 : Seq Γ (iff (query 73 511 611) (edge 73 511 611)) :=
    ((Seq.mp.liftTree readGraph).inst 511 (by decide +kernel)).inst 611 (by decide +kernel)
  have d1 := (m1.mp r.second.first).first
  have e1 := q1.second.mp r.second.first
  have m2 : Seq Γ (imp (edge 73 512 612) (conj (mem 512 D) (mem 612 107))) :=
    (t.inst 512 (by decide +kernel)).inst 612 (by decide +kernel)
  have q2 : Seq Γ (iff (query 73 512 612) (edge 73 512 612)) :=
    ((Seq.mp.liftTree readGraph).inst 512 (by decide +kernel)).inst 612 (by decide +kernel)
  have d2 := (m2.mp r.second.second.first).first
  have e2 := q2.second.mp r.second.second.first
  have m3 : Seq Γ (imp (edge 73 513 613) (conj (mem 513 D) (mem 613 107))) :=
    (t.inst 513 (by decide +kernel)).inst 613 (by decide +kernel)
  have q3 : Seq Γ (iff (query 73 513 613) (edge 73 513 613)) :=
    ((Seq.mp.liftTree readGraph).inst 513 (by decide +kernel)).inst 613 (by decide +kernel)
  have d3 := (m3.mp r.second.second.second).first
  have e3 := q3.second.mp r.second.second.second
  have d : Seq Γ test := Seq.pair (Seq.pair d0 (Seq.pair d1 (Seq.pair d2 d3)))
    (Seq.pair e0 (Seq.pair e1 (Seq.pair e2 e3)))
  exact d.intro.intro.proof

end LTF.UG2.FrameTuple
