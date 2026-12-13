import LTF.UG2.LowTrim
import LTF.UG2.LowEnter

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/Sites.lean. -/
/-! Keep the surrounding height, its domain and the original comparison
map free. The inner height, inner domain and both image parameters have
independent names until all comparisons have been assembled. -/
namespace LTF.UG2.LowProof
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D)
open RankRule (sub)
open Coordinate (total)
open EntryCanon (query)
open Descent (edge)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt)

def domainLevel : Rule layered (Small.level 27 30) := by
  let p := conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  have a : Seq [layered] layered := Seq.top
  have h : Seq [layered] p := Seq.pair a.second.first.first a.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 96 p (Small.level 27 30) (by decide))).mp h).intro.proof

private def inner : Rule (Small.level 27 30) (all 128 (all 121 (imp (layer 128 121)
    (conj (mem 128 D) (conj (mem 121 D) (sub 121 D)))))) := by
  let Γ := [layer 128 121,Small.level 27 30]
  have s : Rule (Small.level 27 30) Square.rankData := Alpha.sound 96 _ _ (by decide)
  have h : Seq Γ Square.rankData := (Seq.mp.liftTree s).mp Seq.top.weak
  have p : Seq Γ (layer 128 121) := Seq.top
  have a : Seq Γ (imp (mem 128 27) (mem 128 D)) :=
    ((Seq.mp.liftTree onLevel).mp h).inst 128 (by decide)
  have b := (((Seq.mp.liftTree Square.innerLevels).mp h).spec.spec.mp p).first
  have tr : Seq Γ (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have t : Seq Γ (imp (mem 121 D) (all 41 (imp (mem 41 121) (mem 41 D)))) :=
    (tr.mp h).inst 121 (by decide)
  have c : Seq Γ (sub 121 D) := Alpha.convert (t.mp b) (by decide)
  have v := Seq.pair (a.mp p.first) (Seq.pair b c)
  exact (Seq.gen 128 (Seq.gen 121 v.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def sites := conj (mem 64 27) (conj (mem 64 117) (conj (mem 64 D)
  (conj (mem 68 D) (conj (sub 68 117) (sub 68 D)))))
def containedCut := conj (mem 64 116) (Small.level 64 68)

def positions : Rule layered (imp condition (imp containedCut sites)) := by
  let Γ := [containedCut,condition,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have c : Seq Γ condition := Seq.top.weak
  have n : Seq Γ containedCut := Seq.top
  have l := (Seq.mp.liftTree domainLevel).mp h
  have a : Seq Γ (Small.level 116 117) := Seq.pair c.second.first c.first.second
  have tr : Seq Γ (Endpoint.trans 27) := Alpha.convert l.first.first.first (by decide)
  have x : Seq Γ (imp (mem 116 27) (all 41 (imp (mem 41 116) (mem 41 27)))) :=
    tr.inst 116 (by decide)
  have y : Seq Γ (imp (mem 64 116) (mem 64 27)) := (x.mp c.first.first).inst 64 (by decide)
  have d := y.mp n.first
  have u : Seq Γ (imp (Small.level 116 117) (all 128 (all 121 (imp
      (conj (mem 128 116) (Small.rank 128 121))
      (conj (mem 128 117) (conj (mem 121 117) (sub 121 117))))))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize D inner))).inst 116 (by decide)).inst 117
      (by decide)
  have p : Seq Γ (imp (conj (mem 64 116) (Small.rank 64 68))
      (conj (mem 64 117) (conj (mem 68 117) (sub 68 117)))) :=
    ((u.mp a).inst 64 (by decide)).inst 68 (by decide)
  have q : Seq Γ (imp (layer 64 68) (conj (mem 64 D) (conj (mem 68 D) (sub 68 D)))) :=
    (((Seq.mp.liftTree inner).mp l).inst 64 (by decide)).inst 68 (by decide)
  have b := p.mp (Seq.pair n.first n.second.second)
  have e := q.mp (Seq.pair d n.second.second)
  have r := Seq.pair d (Seq.pair b.first (Seq.pair e.first (Seq.pair e.second.first
    (Seq.pair b.second.second e.second.second))))
  exact r.intro.intro.intro.proof

def unique := all 109 (imp (edge 119 64 109) (eq 109 70))
def selectedEntry : Rule (total 108 D) (imp sites (imp (agreesAt 117 108 119)
    (imp (edge 119 64 70) (conj (edge 108 64 70) unique)))) := by
  let Γ := [edge 119 64 70,agreesAt 117 108 119,sites,total 108 D]
  have h : Seq Γ (total 108 D) := Seq.top.weak.weak.weak
  have p : Seq Γ sites := Seq.top.weak.weak
  have s : Seq Γ (agreesAt 117 108 119) := Seq.top.weak
  have t : Seq Γ (imp (mem 64 117) (all 105 (iff (edge 108 64 105) (edge 119 64 105)))) :=
    s.inst 64 (by decide)
  have e := t.mp p.second.first
  have x : Seq Γ (iff (edge 108 64 70) (edge 119 64 70)) := e.inst 70 (by decide)
  have y : Seq Γ (iff (edge 108 64 109) (edge 119 64 109)) := e.inst 109 (by decide)
  have a := x.second.mp Seq.top
  have v := Tree.generalize 20 (.generalize 21 (.generalize 22 EntryCanon.canonical))
  have b : Seq Γ (iff (query 108 64 70) (edge 108 64 70)) :=
    (((Seq.mp.liftTree v).inst 108 (by decide)).inst 64 (by decide)).inst 70 (by decide)
  have c : Seq Γ (iff (query 108 64 109) (edge 108 64 109)) :=
    (((Seq.mp.liftTree v).inst 108 (by decide)).inst 64 (by decide)).inst 109 (by decide)
  have m : Seq Γ (imp (total 108 D) (Coordinate.single 108 D)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 108 (by decide)).inst D (by decide)
  have d : Seq Γ (imp (mem 64 D) (Coordinate.singleAt 108 64)) :=
    (m.mp h).inst 64 (by decide)
  have j : Seq Γ (imp (query 108 64 109) (imp (query 108 64 70) (eq 109 70))) :=
    ((d.mp p.second.second.first).inst 109 (by decide)).inst 70 (by decide)
  have w := (j.weak.mp (c.second.weak.mp (y.second.weak.mp Seq.top))).mp (b.second.mp a).weak
  have r : Seq Γ unique := Seq.gen 109 w.intro (fresh (by decide))
  exact (Seq.pair a r).intro.intro.intro.intro.proof

def nextLevel : Rule (total 108 D) (imp sites (ex 73 (edge 108 68 73))) := by
  let Γ := [sites,total 108 D]
  have h : Seq Γ (total 108 D) := Seq.top.weak
  have d : Seq Γ sites := Seq.top
  have a : Seq Γ (imp (mem 68 D) (ex 37 ((LevelQuery.unique 108).change 36 68))) :=
    h.inst 68 (by decide)
  have b : Seq Γ (iff (query 108 68 37) (edge 108 68 37)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 68 (by decide)).inst 37 (by decide)
  have x : Seq Γ (ex 37 (edge 108 68 37)) := by
    apply Seq.obtainEx (a.mp d.second.second.second.first) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (b.first.weak.mp Seq.top.first)
  have v : Seq Γ (ex 73 (edge 108 68 73)) := Alpha.convert x (by decide)
  exact v.intro.intro.proof

def meet : Rule sites (imp (agreesAt 117 108 119)
    (imp (agreesAt 68 108 74) (agreesAt 68 119 74))) := by
  let Γ := [mem 104 68,agreesAt 68 108 74,agreesAt 117 108 119,sites]
  have p : Seq Γ sites := Seq.top.weak.weak.weak
  have s : Seq Γ (agreesAt 117 108 119) := Seq.top.weak.weak
  have t : Seq Γ (agreesAt 68 108 74) := Seq.top.weak
  have d : Seq Γ (imp (mem 104 68) (mem 104 117)) :=
    p.second.second.second.second.first.inst 104 (by decide)
  have a := s.spec.mp (d.mp Seq.top)
  have b := t.spec.mp Seq.top
  have l := Seq.intro (b.spec.first.weak.mp (a.spec.second.weak.mp Seq.top))
  have r := Seq.intro (a.spec.first.weak.mp (b.spec.second.weak.mp Seq.top))
  have v := Seq.gen 105 (Seq.pair l r) (fresh (by decide))
  exact (Seq.gen 104 v.intro (fresh (by decide))).intro.intro.intro.proof

end LTF.UG2.LowProof
