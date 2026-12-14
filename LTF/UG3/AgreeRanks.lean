import LTF.UG3.TargetIndex
import LTF.UG3.LowerBound
import LTF.UG3.UpperBound
import LTF.UG3.Layers

/-! Both the source and target rank stages are read from their
own full hierarchies. Compare the transported graph with the
target hierarchy by the two inclusions. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Projection (fresh)
open RankRule (H sub)
open Height (D)
open EntryCanon (query)
open Square (readyRank rankData)
set_option maxRecDepth 8192

def lookup := conj readyRank (query H 61 62)
def find : Rule rankData (imp (layer 61 62) (ex H lookup)) := by
  let Γ := [layer 61 62,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have d : Seq Γ Square.downward := Alpha.convert h.first.first.second.first (by decide)
  have w : Seq Γ (ex H lookup) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Square.rankWitness).mp h) _ (fresh (by decide)) (by decide)
    let Δ := readyRank::Γ
    have r : Seq Δ readyRank := Seq.top
    have t : Seq Δ (imp (layer 61 62) (query H 61 62)) :=
      (((Seq.mp.liftTree Square.queriesAt).mp (Seq.pair d.weak r)).inst 61
        (by decide)).inst 62 (by decide)
    exact Seq.witness H (Seq.pair r (t.mp Seq.top.weak))
  exact w.intro.intro.proof

private def layerEntry : Rule rankData (imp (mem 61 27)
    (ex 62 (conj (Narrow.rank 61 62) (ex H lookup)))) := by
  let Γ := [mem 61 27,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have t : Seq Γ (imp (mem 61 27) (ex 117 (layer 61 117))) :=
    ((Seq.mp.liftTree Layers.each).mp h).inst 61 (by decide)
  have z : Seq Γ (ex 62 (layer 61 62)) :=
    (Seq.mp.liftTree (Alpha.sound 2 (ex 117 (layer 61 117)) (ex 62 (layer 61 62))
      (by decide))).mp (t.mp Seq.top)
  have v : Seq Γ (ex 62 (conj (Narrow.rank 61 62) (ex H lookup))) := by
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    have p : Seq (layer 61 62::Γ) (layer 61 62) := Seq.top
    exact Seq.witness 62 (Seq.pair p.second (((Seq.mp.liftTree find).mp h.weak).mp p))
  exact v.intro.intro.proof

private def higher := ((conj OpenB.low OpenB.domainStage).change 1 106).change 3 107
private def targetData : Rule (valid 108 106) higher := by
  let p := valid 108 106
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (OpenB.read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
  have h : Seq [p] p := Seq.top
  have k : Seq [p] src := Seq.pair h.second.first h.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 80 src higher (by decide +kernel))).mp k).intro.proof

private def ranks := (readyRank.change 27 106).change D 107
private def entry := conj ranks (query H 70 76)

private def existsEntry : Rule (valid 108 106) (imp (mem 70 106)
    (ex 76 (conj (Narrow.rank 70 76) (ex H entry)))) := by
  let p := valid 108 106
  have y : Seq [p] higher := ⟨targetData⟩
  have s := Tree.generalize 27 (.generalize D (.generalize 61 layerEntry))
  have t : Seq [p] (imp higher (imp (mem 70 106)
      (ex 62 (conj (Narrow.rank 70 62) (ex H (conj ranks (query H 70 62))))))) :=
    (((Seq.mp.liftTree s).inst 106 (by decide +kernel)).inst 107 (by decide +kernel)).inst 70 (by decide +kernel)
  let a := ex 62 (conj (Narrow.rank 70 62) (ex H (conj ranks (query H 70 62))))
  let b := ex 76 (conj (Narrow.rank 70 76) (ex H entry))
  have d : Seq [mem 70 106,p] a := (t.mp y).weak.mp Seq.top
  exact ((Seq.mp.liftTree (Alpha.sound 2 a b (by decide +kernel))).mp d).intro.intro.proof

private def upper : Rule ranks (imp (conj (mem 70 106) (query H 70 76))
    (imp (Endpoint.trans 107) (imp (conj (mem 70 107) (mem 73 107))
      (imp (Projection.record 107 75 70 73) (sub 73 76))))) := by
  have t := Tree.generalize 27 (.generalize D (.generalize 61 (.generalize 62
    (.generalize 75 (.generalize 74 Projection.upperBound)))))
  have a := Seq.mp.liftTree (Δ:=[]) t
  exact ((((((a.inst 106 (by decide +kernel)).inst 107 (by decide +kernel)).inst 70
    (by decide +kernel)).inst 76 (by decide +kernel)).inst 73 (by decide +kernel)).inst 75
    (by decide +kernel)).proof

private def equal : Rule (Relative.model 107) (imp index (imp moved
    (imp entry (eq 76 73)))) := by
  let Γ := [entry,moved,index,Relative.model 107]
  have h : Seq Γ (Relative.model 107) := Seq.top.weak.weak.weak
  have b : Seq Γ index := Seq.top.weak.weak
  have m : Seq Γ moved := Seq.top.weak
  have e : Seq Γ entry := Seq.top
  have a := (((((Seq.mp.liftTree upper).mp e.first).mp
    (Seq.pair b.first e.second)).mp h.first).mp m.first).mp m.second.first
  have c := (((((Seq.mp.liftTree lowerBound).mp e.first.first.first).mp h).mp
    b.second.first).mp m.first).mp m.second.second.first
  have d := (c.mp m.second.first.first).mp e.second
  have s : Seq Γ (imp (all 2 (iff (mem 2 76) (mem 2 73))) (eq 76 73)) :=
    ((Seq.ax .ext).inst 76 (by decide)).inst 73 (by decide)
  have w : Seq Γ (all 2 (iff (mem 2 76) (mem 2 73))) :=
    Seq.gen 2 (Seq.pair (d.inst 2 (by decide)) (a.inst 2 (by decide))) (fresh (by decide))
  exact (s.mp w).intro.intro.intro.intro.proof

def conclude : Rule (valid 108 106) (imp index (imp moved (Narrow.level 70 73))) := by
  let Γ := [moved,index,valid 108 106]
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have b : Seq Γ index := Seq.top.weak
  have h := (Seq.mp.liftTree Relative.targetModel).mp v
  have a := (((Seq.mp.liftTree equal).mp h).mp b).mp Seq.top
  have z := ((Seq.mp.liftTree existsEntry).mp v).mp b.first
  have t : Seq Γ (Narrow.rank 70 73) := by
    apply Seq.obtainEx z _ (fresh (by decide +kernel)) (by decide)
    let p := conj (Narrow.rank 70 76) (ex H entry)
    have k : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx k.second _ (fresh (by decide +kernel)) (by decide)
    exact eqMove (a.weak.weak.mp Seq.top) k.first.weak (by decide)
  exact (Seq.pair b.second.second t).intro.intro.intro.proof

end LTF.UG3.Ascent
