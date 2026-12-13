import LTF.UG3.HistoryStep
import LTF.UG3.Sample

namespace LTF.UG3.History
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D)
open Descent (edge I)
open RankRule (H sub)
set_option maxRecDepth 8192

private def segment := conj (layer 128 121) (point 61 62)
private def position := conj (mem 61 27) (EntryCanon.query H 61 62)
private def pair := conj (mem 61 D) (mem 62 D)

private def coordinates : Rule layered (imp Square.readyRank (imp position pair)) := by
  let Γ := [position,Square.readyRank,layered]
  have t : Seq Γ position := Seq.top
  have h : Seq Γ Square.readyRank := Seq.top.weak
  have a : Seq Γ (imp (mem 61 27) (mem 61 D)) :=
    ((Seq.mp.liftTree Interpolation.below).mp Seq.top.weak.weak).inst 61 (by decide)
  have r : Seq Γ (imp (EntryCanon.query H 27 D) (RankPair.rule 27 D)) :=
    (h.first.first.inst 27 (by decide)).inst D (by decide)
  have b : Seq Γ (iff (mem 62 D) (RankPair.test 27 62)) :=
    (r.mp h.first.second.first).inst 62 (by decide)
  have s : Seq Γ (sub 62 62) := Seq.gen 16 (Seq.self _) (fresh (by decide))
  have u : Seq Γ (ex 13 (RankPair.earlier 27 62 61 13)) := by
    let n := all 13 (neg (RankPair.earlier 27 62 61 13))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair t.first (Seq.pair t.second s)).weak (w.inst 62 (by decide))
  have z : Seq Γ (RankPair.test 27 62) := by
    let n := all 2 (neg (ex 13 (RankPair.earlier 27 62 2 13)))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny u.weak (w.inst 61 (by decide))
  exact (Seq.pair (a.mp t.first) (b.second.mp z)).intro.intro.intro.proof

private def separate : Tree (ex 66 sliced) := by
  let q := conj (piece H 121 122) (Square.direct H 122)
  have d : Seq [] (ex 122 q) :=
    (Seq.mp.liftTree (.generalize 115 Square.cutWithDomain)).inst H (by decide)
  exact ((Seq.mp.liftTree (Alpha.sound 64 (ex 122 q) (ex 66 sliced) (by decide))).mp d).proof

private def useSegment : Rule layered (imp RankBridge.raw (imp position
    (imp segment (imp sliced graph)))) := by
  let Γ := [sliced,segment,position,RankBridge.raw,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have k : Seq Γ segment := Seq.top.weak
  have m : Seq Γ sliced := Seq.top
  have w : Seq Γ position := Seq.top.weak.weak
  have v := ((Seq.mp.liftTree Square.layerFacts).mp h).spec.spec.mp k.first
  have d : Seq Γ (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have t : Seq Γ model := Seq.pair (d.mp ((Seq.mp.liftTree Square.fromLayered).mp h)) v
  have g : Seq Γ (imp model (imp sliced (imp (point 61 62)
      (imp (EntryCanon.query H 61 62) (edge 66 61 62))))) :=
    ((Seq.mp.liftTree (.generalize 68 (.generalize 69 storeEntry))).inst 61
      (by decide)).inst 62 (by decide)
  have p : Seq Γ (imp (pieceAt H 121 66) (mem 66 D)) :=
    (((Seq.mp.liftTree Square.pieceMem).mp h).inst H (by decide)).spec.inst 66 (by decide)
  have r := p.mp (Seq.witness 128 (Seq.pair k.first m.first))
  have a := (((g.mp t).mp m).mp k.second).mp w.second
  have b := (((Seq.mp.liftTree downward).mp Seq.top.weak.weak.weak).mp t).mp m
  have y : Seq Γ graph := Seq.pair r (Seq.pair m.first.first (Seq.pair a b))
  exact y.intro.intro.intro.intro.intro.proof

private def cover (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp pair (ex 121 (ex 128 segment))) := by
  let Γ := [pair,ready]
  let p := conj (ex 128 (layer 128 121)) (point 61 62)
  have f : Seq Γ (imp pair (ex 121 p)) :=
    (((Seq.mp.liftTree (Square.jointly unit units)).mp Seq.top.weak).inst 61
      (by decide)).inst 62 (by decide)
  have d : Seq Γ (ex 121 (ex 128 segment)) := by
    apply Seq.obtainEx (f.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    have h : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx h.first _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 121 (Seq.witness 128 (Seq.pair Seq.top h.second.weak))
  exact d.intro.intro.proof

/-- The original hierarchy itself need not belong to D. This clean
    graph in D still contains the requested entry and every downward
    witness needed to bound its image. -/
def construct (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp Square.readyRank (imp (mem 61 27)
      (imp (EntryCanon.query H 61 62) (ex 66 graph)))) := by
  let Γ := [EntryCanon.query H 61 62,mem 61 27,Square.readyRank,ready]
  have d : Seq Γ ready := Seq.top.weak.weak.weak
  have h : Seq Γ Square.readyRank := Seq.top.weak.weak
  have l : Seq Γ layered := d.first.first.first.first.first.first
  have v : Seq Γ position := Seq.pair Seq.top.weak Seq.top
  have r := (((Seq.mp.liftTree coordinates).mp l).mp h).mp v
  have e := ((Seq.mp.liftTree (cover unit units)).mp d).mp r
  have f := (((Seq.mp.liftTree useSegment).mp l).mp h.first.first).mp v
  have z : Seq Γ (ex 66 graph) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 66 ((f.weak.weak.mp Seq.top).weak.mp Seq.top)
  exact z.intro.intro.intro.intro.proof

end LTF.UG3.History
