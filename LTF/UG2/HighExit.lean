import LTF.UG2.HighBounds
import LTF.UG2.HighDomain
import LTF.UG2.Canonical

/-! G14. Eligibility after lifting, adapted from integration/UG3,
LTF/UG3/Eligible.lean. The new ordinal belongs to the left target
rank. Reading its bound back at eta avoids assuming any outer ordinal
data about the input column. -/
namespace LTF.UG2.HighProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (carrierData layered eligible valid agrees)
open Height (D K i j V small)
open Descent (edge)
open Relation (fresh)
open Small (le)
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

private def comparison := conj (OpenB.read (LTF.B.EmbeddingFormula.limit (106 : Fin 120)))
  (conj (OpenB.read (LTF.B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
    (conj (OpenB.read (LTF.B.EmbeddingFormula.elementary (108 : Fin 120) 30 107))
      (agrees K 108)))
private def restriction := ex 107 (ex 108 comparison)
private def unique := all 109 (imp (edge K 27 109) (eq 109 106))
private def localMap := all 106 (imp (edge K 27 106) (conj unique restriction))
private def atGamma := conj (edge K 27 106) (mem 106 j)
private def base := conj ThinProof.levels (conj ThinProof.long
  (conj localMap (conj (Endpoint.trans 90) (mem j 90))))

private def estimate : Rule base (imp atGamma (le 106 90)) := by
  let Γ := [atGamma,base]
  have h : Seq Γ base := Seq.top.weak
  have w := h.second.second.second
  have k : Seq Γ (imp (mem 106 j) (mem 106 90)) :=
    ((w.first.inst j (by decide)).mp w.second).inst 106 (by decide)
  have f := k.mp (Seq.top : Seq Γ atGamma).second
  exact (Seq.intro (Seq.boom (q := eq 106 90) f.weak Seq.top)).intro.intro.proof

private def atCut : Rule base (imp atGamma (imp unique (imp comparison (eligible K)))) := by
  let Γ := [comparison,unique,atGamma,base]
  have h : Seq Γ base := Seq.top.weak.weak.weak
  have d : Seq Γ atGamma := Seq.top.weak.weak
  have c : Seq Γ comparison := Seq.top
  have u : Seq Γ unique := Seq.top.weak
  have v := ((Seq.mp.liftTree estimate).mp h).mp d
  have t := (((Seq.mp.liftTree ThinProof.escape).mp h.first).mp h.second.first).mp
    c.second.second.second
  have w : Seq Γ (valid 108 106) := Seq.pair v
    (Seq.pair c.first (Seq.pair c.second.first (Seq.pair c.second.second.first t)))
  have m : Seq Γ (eligible K) := Seq.witness 106 (Seq.witness 107 (Seq.witness 108
    (Seq.pair w (Seq.pair c.second.second.second (Seq.pair d.first u)))))
  exact m.intro.intro.intro.intro.proof

private def enter : Rule base (imp (ex 106 atGamma) (eligible K)) := by
  have h : Seq [atGamma,base] base := Seq.top.weak
  have v : Seq [atGamma,base] atGamma := Seq.top
  have s := h.second.second.first.spec.mp v.first
  have f := (((Seq.mp.liftTree atCut).mp h).mp v).mp s.first
  have r := (Height.unpack [107,108] (f.weak.mp Seq.top) (by decide +kernel)).intro.mp s.second
  exact (Height.unpack [106] r (by decide +kernel)).intro.intro.proof

private def recover : Rule carrierData (imp (mem 27 i) (imp Small.high localMap)) := by
  let Γ := [Small.high,mem 27 i,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak.weak
  have s : Seq Γ Small.high := Seq.top
  have l := (Seq.mp.liftTree LowProof.domainLevel).mp h.first.first.first.first
  have t := (Seq.mp.liftTree domainTruth).mp h.first.first.second.first
  have p : Seq Γ (imp (mem 27 i) (imp (Small.level 27 30)
      (imp (Small.truthOn 30) (Small.testOn 30 K)))) :=
    s.second.second.second.second.first.spec.inst D (by decide +kernel)
  have k := ((p.mp Seq.top.weak).mp l).mp t
  have a := Canonical.verified (Small.testOn 30 K) localMap
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ((Seq.mp.liftTree a).mp k).intro.intro.intro.proof

private def atHeight : Rule carrierData (imp (mem 27 i) (imp Small.high
    (imp (mem j 90) (eligible K)))) := by
  let Γ := [mem j 90,Small.high,mem 27 i,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak.weak.weak
  have l := h.first.first.first.first
  have s : Seq Γ Small.high := Seq.top.weak
  have m : Seq Γ (mem 27 i) := Seq.top.weak.weak
  have t : Seq Γ (Endpoint.trans 27) := Alpha.convert l.second.first.first.first.first (by decide)
  have u : Seq Γ (Endpoint.trans i) := Alpha.convert s.first.first.first.first (by decide)
  have e : Seq Γ (Endpoint.trans 90) := Alpha.convert l.second.first.second.second.first.first
    (by decide)
  have a := (Seq.mp.liftTree LowProof.below).mp l
  have v : Seq Γ ThinProof.levels := Seq.pair t (Seq.pair u (Seq.pair m a))
  have k := (((Seq.mp.liftTree recover).mp h).mp m).mp s
  have b : Seq Γ base := Seq.pair v (Seq.pair s.second.second.second.first
    (Seq.pair k (Seq.pair e Seq.top)))
  have d : Seq Γ (ex 106 atGamma) :=
    Alpha.convert (s.second.second.first.spec.mp m) (by decide)
  exact (((Seq.mp.liftTree enter).mp b).mp d).intro.intro.intro.intro.proof

def result := conj (mem K Height.pool) (subset D V)

def finish : Rule carrierData (imp Small.actual (imp (mem 27 i) (imp Small.high
    (imp (mem K 290) (imp (mem j 290) result))))) := by
  let Γ := [mem j 290,mem K 290,Small.high,mem 27 i,Small.actual,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak.weak.weak.weak.weak
  have a : Seq Γ Small.actual := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (mem 27 i) := Seq.top.weak.weak.weak
  have s : Seq Γ Small.high := Seq.top.weak.weak
  have l := h.first.first.first.first
  have z := ((((Seq.mp.liftTree located).mp l).mp a).mp Seq.top.weak).mp Seq.top
  have t := z.mp s.second.first
  have e := ((((Seq.mp.liftTree atHeight).mp h).mp m).mp s).mp t.second
  have p : Seq Γ (iff (mem K Height.pool) (conj (mem K 84) (eligible K))) :=
    h.first.second.inst K (by decide +kernel)
  have v := (((Seq.mp.liftTree above).mp l).mp s.first).mp m
  exact (Seq.pair (p.second.mp (Seq.pair t.first e)) v).intro.intro.intro.intro.intro.intro.proof

def sampled : Rule carrierData (imp Column.sample (imp Small.high
    (imp (mem K 290) (imp (mem j 290) result)))) := by
  let Γ := [Column.sample,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak
  have c : Seq Γ Column.sample := Seq.top
  have a : Seq Γ Small.actual := c.second.first
  have m : Seq Γ (mem 27 i) := c.second.second.second.second.second.second.second.second
  exact ((((Seq.mp.liftTree finish).mp h).mp a).mp m).intro.intro.proof

def exit : Rule carrierData (imp Height.source (imp Column.sample (imp Small.high
    (imp Small.observations (imp (mem K 290) (imp (mem j 290)
      (imp (mem small D) (conj (mem K Height.pool) (all 15 (imp (mem 15 D) (mem 15 V))))))))))) := by
  let Γ := [mem small D,mem j 290,mem K 290,Small.observations,Small.high,Column.sample,
    Height.source,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have a : Seq Γ Column.sample := Seq.top.weak.weak.weak.weak.weak
  have s : Seq Γ Small.high := Seq.top.weak.weak.weak.weak
  have q := (((Seq.mp.liftTree sampled).mp h).mp a).mp s
  exact ((q.mp Seq.top.weak.weak).mp Seq.top.weak).intro.intro.intro.intro.intro.intro.intro.intro.proof

end LTF.UG2.HighProof
