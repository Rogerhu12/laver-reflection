import LTF.UG2.LowComparison
import LTF.UG2.LowOuter

/-! G14. The height for the small certificate is the actual image of
116. The same transfer of limit stages needed by comparisons gives
its ordinal proof. Nesting handles the case of equality at eta. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (valid layer layered carrierData)
open Height (D small)
open Relation (fresh)
open Descent (edge)
open EntryCanon (query)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def point := conj (edge 108 116 small) (mem small 107)

private def applyIndex : Rule (valid 108 106) (imp (mem 116 D) (ex small point)) := by
  let Γ := [mem 116 D,valid 108 106]
  have h : Seq Γ (valid 108 106) := Seq.top.weak
  have t := ((Seq.mp.liftTree comparisonFacts).mp h).first
  have a : Seq Γ (imp (mem 116 D) (ex 37 ((LevelQuery.unique 108).change 36 116))) :=
    t.inst 116 (by decide)
  have b : Seq Γ (all 116 (all small (imp (query 108 116 small) (mem small 107)))) :=
    Alpha.convert h.second.second.second.first.first.second (by decide)
  have k : Seq Γ (iff (query 108 116 small) (edge 108 116 small)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 116 (by decide)).inst small (by decide)
  have r : Seq Γ (ex small point) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    let p := (LevelQuery.unique 108).change 36 116
    have v : Seq (p::Γ) p := Seq.top
    exact Seq.witness small (Seq.pair (k.first.weak.mp v.first) (b.spec.spec.weak.mp v.first))
  exact r.intro.intro.proof

private def applyLevel : Rule (Coordinate.total 108 D) (imp (mem 117 D)
    (ex 75 (edge 108 117 75))) := by
  let Γ := [mem 117 D,Coordinate.total 108 D]
  have h : Seq Γ (Coordinate.total 108 D) := Seq.top.weak
  have z : Seq Γ (imp (mem 117 D) (ex 37 ((LevelQuery.unique 108).change 36 117))) :=
    h.inst 117 (by decide)
  have k : Seq Γ (iff (query 108 117 37) (edge 108 117 37)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 108 (by decide)).inst 117 (by decide)).inst 37 (by decide)
  have e : Seq Γ (ex 37 (edge 108 117 37)) := by
    apply Seq.obtainEx (z.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (k.first.weak.mp Seq.top.first)
  have u : Seq Γ (ex 75 (edge 108 117 75)) := Alpha.convert e (by decide)
  exact u.intro.intro.proof

private def height : Rule rankImages (imp condition (imp (edge 108 116 small)
    (imp (edge 108 117 75) (Small.ordinal small)))) := by
  let Γ := [edge 108 117 75,edge 108 116 small,condition,rankImages]
  have h : Seq Γ rankImages := Seq.top.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak
  have t : Seq Γ (imp (conj (mem 116 27) (conj (Small.level 116 117)
      (conj (edge 108 116 small) (edge 108 117 75)))) (Small.level 37 75)) :=
    (((h.inst 116 (by decide)).inst 117 (by decide)).inst small (by decide)).inst 75 (by decide)
  have k := t.mp (Seq.pair c.first.first (Seq.pair (Seq.pair c.second.first c.first.second)
    (Seq.pair Seq.top.weak Seq.top)))
  have x : Seq Γ (Endpoint.trans small) := Alpha.convert k.first.first.first (by decide)
  have y : Seq Γ (all 64 (imp (mem 64 small) (Endpoint.trans 64))) :=
    Alpha.convert k.first.first.second.first (by decide)
  exact (Seq.pair x y).intro.intro.intro.intro.proof

def boundExists : Rule layered (imp (valid 108 106) (imp condition
    (imp rankImages (ex small boundData)))) := by
  let Γ := [rankImages,condition,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have c : Seq Γ condition := Seq.top.weak
  have a : Seq Γ (imp (mem 116 27) (mem 116 D)) :=
    ((Seq.mp.liftTree below).mp h).inst 116 (by decide)
  have r : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 116 (by decide)).inst 117 (by decide)
  have e := ((Seq.mp.liftTree applyIndex).mp v).mp (a.mp c.first.first)
  have m := ((Seq.mp.liftTree applyLevel).mp ((Seq.mp.liftTree comparisonFacts).mp v).first).mp
    (r.mp c.first).first
  have z : Seq Γ (imp (mem small 107) (mem small 91)) :=
    (((Seq.mp.liftTree included).mp h).mp v).inst small (by decide)
  have f := ((Seq.mp.liftTree height).mp (Seq.top : Seq Γ rankImages)).mp c
  have d : Seq Γ (ex small boundData) := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide)
    apply Seq.obtainEx m.weak _ (fresh (by decide +kernel)) (by decide)
    have q : Seq (edge 108 117 75::point::Γ) point := Seq.top.weak
    have o := (f.weak.weak.mp q.first).mp Seq.top
    exact Seq.witness small (Seq.pair q.first (Seq.pair (z.weak.weak.mp q.second) o))
  exact d.intro.intro.intro.intro.proof

private def checks := conj rankImages restrictionTruth

private def initialGraph : Rule layered (imp condition (imp checks (imp view
    (Small.existsIn 91)))) := by
  let Γ := [view,checks,condition,layered]
  have l : Seq Γ layered := Seq.top.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak
  have h : Seq Γ view := Seq.top
  have z : Seq Γ checks := Seq.top.weak
  have b := ((((Seq.mp.liftTree boundExists).mp l).mp h.first).mp c).mp z.first
  have k := (((Seq.mp.liftTree outerGraph).mp l).mp h.first).mp c.first
  have m := (((((Seq.mp.liftTree fromRestrictions).mp l).mp h.first).mp c).mp z.first).mp z.second
  have u := (((Seq.mp.liftTree withComparisons).mp l).mp c).mp h
  exact (((u.mp b).mp k).mp m).intro.intro.intro.intro.proof

def assemble (rank : Rule layered (imp (valid 108 106) rankImages))
    (truth : Rule layered (imp (valid 108 106) restrictionTruth)) :
    Rule carrierData (imp (Stage.elt 41) (imp condition (Small.existsIn 91))) := by
  let Γ := [condition,Stage.elt 41,carrierData]
  have c : Seq Γ condition := Seq.top
  have h : Seq Γ carrierData := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree source).mp h).mp Seq.top.weak
  have l := h.first.first.first.first
  have f := ((Seq.mp.liftTree initialGraph).mp l).mp c
  have v : Seq (view::Γ) view := Seq.top
  have m := ((Seq.mp.liftTree rank).mp l.weak).mp v.first
  have r := ((Seq.mp.liftTree truth).mp l.weak).mp v.first
  have d := (f.weak.mp (Seq.pair m r)).mp v
  exact ((Height.unpack [106,107,108] d (by decide +kernel)).intro.mp (a.mp c)).intro.intro.intro.proof

end LTF.UG2.LowProof