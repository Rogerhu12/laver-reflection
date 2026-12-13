import LTF.UG2.AbsCandidate

/-! G14. External and internal comparison cuts agree. The antecedent
truthOn is also compared in both directions. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Ordered (op)
open EntryCanon (query)
open Relation (fresh)
open Relativize (rel ident together negative arrow equiv bounded boundedEx)
open Small (witnessRel obtainRel)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
open Descent (edge)

private def one := all 109 (imp (edge 39 27 109) (eq 109 106))
private def scope := conj model (conj (bothHere 27 68) (here 39))

private def single : Rule scope (reads one) := by
  have h : Seq [scope] scope := Seq.top
  have a := h.first.first.first
  have b : Seq [edge 39 27 109,scope] (bothHere 27 109) :=
    ((((Seq.mp.liftTree (((edgeIn.inst 39 (by decide)).inst 27 (by decide)).inst 109 (by decide)).proof).mp a.weak).mp h.second.second.weak).mp Seq.top)
  have d : Seq [here 109,scope] (reads (edge 39 27 109)) :=
    ((((Seq.mp.liftTree (((edgeRead.inst 39 (by decide)).inst 27 (by decide)).inst 109 (by decide)).proof).mp a.weak).mp h.second.second.weak).mp (Seq.pair h.second.first.first.weak Seq.top))
  exact (bounded 109 (fresh (by decide +kernel)) b.second d (ident (eq 109 106))).intro.proof

private def localRead : Rule scope (reads (Small.localTest 39)) := by
  have h : Seq [scope] scope := Seq.top
  have a := h.first.first.first
  have b : Seq [edge 39 27 106,scope] (bothHere 27 106) :=
    ((((Seq.mp.liftTree (((edgeIn.inst 39 (by decide)).inst 27 (by decide)).inst 106 (by decide)).proof).mp a.weak).mp h.second.second.weak).mp Seq.top)
  have d : Seq [here 106,scope] (reads (edge 39 27 106)) :=
    ((((Seq.mp.liftTree (((edgeRead.inst 39 (by decide)).inst 27 (by decide)).inst 106 (by decide)).proof).mp a.weak).mp h.second.second.weak).mp (Seq.pair h.second.first.first.weak Seq.top))
  have t := ((Seq.mp.liftTree candidateRead).mp h.first).mp
    (Seq.pair h.second.first.second h.second.second)
  have e := together ((Seq.mp.liftTree single).mp h).weak (t.weak.mp b.second)
  exact (bounded 106 (fresh (by decide +kernel)) b.second d e).intro.proof

private def base := conj model (bothHere 35 39)
private def signal := imp (Small.truthOn 68) (Small.localTest 39)
private def inner := all 68 (imp (Small.level 27 68) signal)

private def signalRead : Rule scope (reads signal) := by
  have h : Seq [scope] scope := Seq.top
  have u : Seq [scope] (imp model (imp (here 68) (reads (Small.truthOn 68)))) :=
    (Seq.mp.liftTree (.generalize 3 truthRead)).inst 68 (by decide +kernel)
  have a := (u.mp h.first).mp h.second.first.second
  exact (arrow a ((Seq.mp.liftTree localRead).mp h)).intro.proof

private def innerRead : Rule base (imp (mem 27 35) (reads inner)) := by
  let Γ := [mem 27 35,base]
  have h : Seq Γ base := Seq.top.weak
  have m := h.first.first.first
  have d := ((((Seq.mp.liftTree ((down.inst 35 (by decide)).inst 27 (by decide)).proof).mp m).mp h.second.first).mp Seq.top)
  have f : Seq Γ (imp region (imp (here 27) (imp (here 68) (reads (Small.level 27 68))))) :=
    (Seq.mp.liftTree (.generalize 64 level)).inst 27 (by decide +kernel)
  have a : Seq (Small.level 27 68::Γ) (here 68) :=
    (((h.first.first.second.first.weak.inst 27 (by decide)).inst 68 (by decide)).mp
      d.weak).mp Seq.top.second
  have g : Seq (here 68::Γ) (reads (Small.level 27 68)) :=
    ((f.mp m).mp d).weak.mp Seq.top
  have t : Seq (Small.level 27 68::Γ) scope :=
    Seq.pair h.first.weak (Seq.pair (Seq.pair d.weak a) h.second.second.weak)
  have z := (Seq.mp.liftTree signalRead).mp t
  exact (bounded 68 (fresh (by decide +kernel)) a g z).intro.intro.proof

private def guardSwap : Rule base (reads (Small.comparisons 35 39)) := by
  let u := Small.comparisons 35 39
  have h : Seq [base] base := Seq.top
  have d : Seq [mem 27 35,base] (here 27) :=
    ((((Seq.mp.liftTree ((down.inst 35 (by decide)).inst 27 (by decide)).proof).mp h.first.first.first.weak).mp h.second.first.weak).mp Seq.top)
  have m := ((Seq.mp.liftTree innerRead).mp h).weak.mp
    (Seq.top : Seq [mem 27 35,base] (mem 27 35))
  have l : Seq [rel 250 u,base] (rel 250 u) := Seq.top
  have r : Seq [u,base] u := Seq.top
  have f : Seq [u,base] (rel 250 u) := by
    let Δ := [mem 27 35,here 68,here 27,u,base]
    have y : Seq [mem 27 35,u,base] inner :=
      Seq.gen 68 (r.weak.spec.spec.mp Seq.top) (fresh (by decide +kernel))
    have z : Seq [mem 27 35,u,base] (rel 250 inner) :=
      (m.intro.weak.weak.mp Seq.top).first.mp y
    have w : Seq Δ (rel 250 (imp (Small.level 27 68) signal)) :=
      (z.intro.weak.weak.weak.mp Seq.top).spec.mp Seq.top.weak
    have x := Seq.gen 68 w.intro.intro (fresh (by decide +kernel))
    exact Seq.gen 27 x.intro (fresh (by decide +kernel))
  have g : Seq [rel 250 u,base] u := by
    let Δ := [mem 27 35,rel 250 u,base]
    have y : Seq Δ (here 27) := d.intro.weak.weak.mp Seq.top
    have z : Seq Δ (rel 250 inner) := by
      have a := (l.weak.spec.mp y).spec
      have w : Seq (here 68::Δ) (rel 250 (imp (Small.level 27 68) signal)) :=
        (a.weak.mp Seq.top).mp Seq.top.weak
      exact Seq.gen 68 w.intro (fresh (by decide +kernel))
    have t := (m.intro.weak.weak.mp Seq.top).second.mp z
    have v := Seq.gen 68 t.spec.intro (fresh (by decide +kernel))
    exact Seq.gen 27 v (fresh (by decide +kernel))
  exact (Seq.pair f.intro g.intro).intro.proof

def comparisonsRead : Rule model (imp (bothHere 35 39) (reads (Small.comparisons 35 39))) := by
  have h : Seq [bothHere 35 39,model] base := Seq.pair Seq.top.weak Seq.top
  exact ((Seq.mp.liftTree guardSwap).mp h).intro.intro.proof

end LTF.UG2.Absolute
