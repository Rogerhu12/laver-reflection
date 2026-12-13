import LTF.UG2.LowComparison

/-! G14. Positions of the two arguments of the rank test and their
images under the very same comparison map. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (valid layered layer)
open Height (D)
open EntryCanon (query)
open Descent (edge)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def positionsAtCut := conj (conj (mem 64 D) (mem 68 D))
  (conj (conj (query 108 64 70) (query 108 68 73)) (conj (mem 70 107) (mem 73 107)))

def scope : Rule layered (imp (valid 108 106) (imp sourceCut positionsAtCut)) := by
  let Γ := [sourceCut,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have c : Seq Γ sourceCut := Seq.top
  have p : Seq Γ (imp (mem 64 27) (mem 64 D)) :=
    ((Seq.mp.liftTree below).mp h).inst 64 (by decide)
  have q : Seq Γ (imp (layer 64 68) (conj (mem 68 D) (Endpoint.trans 68))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 64 (by decide)).inst 68 (by decide)
  have s := Seq.pair (p.mp c.first) (q.mp (Seq.pair c.first c.second.first.second)).first
  have f := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have a : Seq Γ (iff (query 108 64 70) (edge 108 64 70)) :=
    (((Seq.mp.liftTree f).inst 108 (by decide)).inst 64 (by decide)).inst 70 (by decide)
  have b : Seq Γ (iff (query 108 68 73) (edge 108 68 73)) :=
    (((Seq.mp.liftTree f).inst 108 (by decide)).inst 68 (by decide)).inst 73 (by decide)
  have u := Seq.pair (a.second.mp c.second.second.first) (b.second.mp c.second.second.second)
  have r : Seq Γ (all 36 (all 37 (imp (query 108 36 37) (mem 37 107)))) :=
    Alpha.convert v.second.second.second.first.first.second (by decide)
  have m : Seq Γ (imp (query 108 64 70) (mem 70 107)) :=
    (r.inst 64 (by decide)).inst 70 (by decide)
  have n : Seq Γ (imp (query 108 68 73) (mem 73 107)) :=
    (r.inst 68 (by decide)).inst 73 (by decide)
  exact (Seq.pair s (Seq.pair u (Seq.pair (m.mp u.first) (n.mp u.second)))).intro.intro.intro.proof

end LTF.UG2.LowProof