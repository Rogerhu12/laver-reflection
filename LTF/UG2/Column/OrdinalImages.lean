/- Adapted for the G14 column construction from LTF/UG3/OrdinalImages.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.OrdinalTruth
import LTF.UG2.Column.Limit
import LTF.UG2.Column.MemberBridge

namespace LTF.UG2.Column.Interpolation
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (F D small j)
open Endpoint (trans)
open Descent (edge)
open EntryCanon (query)
open RankHeight (ordinal)
set_option maxRecDepth 8192

private def customMap : Rule (OpenB.elementary.change 5 108)
    (imp (Three.models 3 4) (Three.sends 108)) := by
  have d : Seq [] (all 5 (imp OpenB.elementary (imp (Three.models 3 4) (Three.sends 5)))) :=
    ⟨.generalize 5 Three.ordinals⟩
  exact (d.inst 108 (by decide +kernel)).proof

private def customTarget : Rule ((OpenB.elementary.change 5 108).change 4 107)
    (imp (Three.models 3 107) (Three.sends 108)) := by
  have d := Seq.mp.liftTree (Δ := []) (.generalize 4 customMap)
  exact (d.inst 107 (by decide +kernel)).proof

private def namedMap : Rule MapCells.renamed (imp (Three.models D 107) (Three.sends 108)) := by
  have d := Seq.mp.liftTree (Δ := []) (.generalize 3 customTarget)
  exact (d.inst D (by decide +kernel)).proof

def highLevel : Rule (valid 108 1) (trans 107) := by
  let stage := (conj OpenB.low OpenB.domainStage).change 3 107
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (1 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (1 : Fin 120) 107))
  have v : Seq [valid 108 1] (valid 108 1) := Seq.top
  have a : Seq [valid 108 1] src := Seq.pair v.second.first v.second.second.first
  have y : Seq [valid 108 1] (imp stage (trans 107)) :=
    (Seq.mp.liftTree (.generalize 3 OpenB.transitiveDomain)).inst 107 (by decide)
  exact (y.mp ((Seq.mp.liftTree (Alpha.sound 64 src stage (by decide))).mp a)).intro.proof

def transmits : Rule (conj layered (valid 108 1)) (Three.sends 108) := by
  let p := conj layered (valid 108 1)
  have h : Seq [p] p := Seq.top
  have s := (Seq.mp.liftTree Square.fromLayered).mp h.first
  have d : Seq [p] (imp Square.rankData (trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have e := (Seq.mp.liftTree highLevel).mp h.second
  have m := (Seq.mp.liftTree MapCells.lower).mp h.second.second.second.second.first
  exact (((Seq.mp.liftTree namedMap).mp m).mp (Seq.pair (d.mp s) e)).intro.proof

private def gammaFacts := conj (trans 27) (LimitPair.down.change 30 27)
def gammaOrdinals := all small (imp (mem small 27) (ordinal small))

def belowGamma : Rule layered gammaOrdinals := by
  let Γ := [mem small 27,gammaFacts]
  have a : Seq Γ gammaFacts := Seq.top.weak
  have b : Seq Γ (mem small 27) := Seq.top
  have d : Seq Γ (imp (mem small 27) (trans small)) := a.second.inst small (by decide)
  have t : Seq Γ (imp (mem small 27) (all 41 (imp (mem 41 small) (mem 41 27)))) :=
    a.first.inst small (by decide)
  have e : Seq Γ (imp (mem 64 small) (mem 64 27)) := (t.mp b).inst 64 (by decide)
  have v : Seq Γ (imp (mem 64 27) (trans 64)) := a.second.inst 64 (by decide)
  have u := Seq.gen 64 (Seq.intro (v.weak.mp (e.weak.mp Seq.top))) (Three.fresh (by decide))
  have w := Seq.gen small (Seq.pair (d.mp b) u).intro (Three.fresh (by decide))
  have h : Seq [layered] layered := Seq.top
  have f := h.second.first.first.first
  have l : Seq [layered] (trans 27) := Three.alpha f.first (by decide)
  have r : Seq [layered] (LimitPair.down.change 30 27) := Three.alpha f.second.first (by decide)
  exact ((Seq.mp.liftTree w.intro.proof).mp (Seq.pair l r)).intro.proof

private def facts := conj gammaOrdinals (conj (all 34 (imp (mem 34 27) (mem 34 D)))
  (conj (agrees F 108) (Three.sends 108)))

private def intoImages : Rule facts ordinalImages := by
  let Γ := [earlier small j,facts]
  have h : Seq Γ facts := Seq.top.weak
  have p : Seq Γ (earlier small j) := Seq.top
  have x : Seq Γ (imp (mem small 27) (mem small D)) := h.second.first.inst small (by decide)
  have a : Seq Γ (imp (mem small D) (all 105 (iff (edge F small 105) (edge 108 small 105)))) :=
    h.second.second.first.inst small (by decide)
  have b : Seq Γ (iff (edge F small j) (edge 108 small j)) :=
    (a.mp (x.mp p.first)).inst j (by decide)
  have t : Seq Γ (iff (query 108 small j) (edge 108 small j)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst small (by decide)).inst j (by decide)
  have m : Seq Γ (imp (query 108 small j) (imp (ordinal small) (ordinal j))) :=
    (h.second.second.second.inst small (by decide)).inst j (by decide)
  have v := (m.mp (t.second.mp (b.first.mp p.second))).mp (h.first.spec.mp p.first)
  exact (Seq.gen small (Seq.gen j v.intro (Three.fresh (by decide)))
    (Three.fresh (by decide))).intro.proof

def sendsOrdinals : Rule opened ordinalImages := by
  have h : Seq [opened] opened := Seq.top
  have c := (Seq.mp.liftTree getCarrier).mp h.first
  have a : Seq [opened] layered := c.first.first.first.first
  have v := h.second.second.first.second.second.second.first
  have d := (Seq.mp.liftTree transmits).mp (Seq.pair a v.first)
  have l := (Seq.mp.liftTree belowGamma).mp a
  have u := (Seq.mp.liftTree below).mp a
  exact ((Seq.mp.liftTree intoImages).mp
    (Seq.pair l (Seq.pair u (Seq.pair v.second d)))).intro.proof

end LTF.UG2.Column.Interpolation
