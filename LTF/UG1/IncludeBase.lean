import LTF.UG1.RelFixes
import LTF.UG1.IncludeDefs

/-! The first layer inclusion from pointwise fixation in the ambient
source. The arguments mention neither a truth relation nor an assignment. -/
namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Junk (clearSlots)
set_option maxRecDepth 16384

private def transitiveStages : Rule restricted (conj (Endpoint.trans 84) (Endpoint.trans 85)) := by
  have h : Seq [restricted] restricted := Seq.top
  have r := h.first.first.second.first
  let first := ((conj OpenB.low OpenB.domainStage).change 1 82).change 3 84
  let second := ((conj OpenB.high OpenB.targetStage).change 2 83).change 4 85
  have a : Seq [restricted] (imp first (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain))).inst 82
      (by decide +kernel)).inst 84 (by decide +kernel)
  have b : Seq [restricted] (imp second (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree (Tree.generalize 2 (Tree.generalize 4 OpenB.transitiveTarget))).inst 83
      (by decide +kernel)).inst 85 (by decide +kernel)
  have i : Seq [restricted] first :=
    Rel.fastConvert (Seq.pair r.first r.second.second.second.second.first) (by decide +kernel)
  have j : Seq [restricted] second :=
    Rel.fastConvert (Seq.pair r.second.first r.second.second.second.second.second) (by decide +kernel)
  exact (Seq.pair (a.mp i) (b.mp j)).intro.proof

private def fixedAll := all 64 (imp (mem 64 61) (query 86 64 64))
private def factors := conj Rel.original (conj
  (conj (mem 61 84) (all 37 (imp (mem 37 61) (mem 37 84))))
  (conj (all 37 (imp (mem 37 63) (mem 37 85)))
    (conj (query 86 61 63) (all 37 (imp (mem 37 61) (query 86 37 37))))))

private def fromFixes : Rule restricted (imp (mem 61 84) (imp (query 86 61 63)
    (imp (all 64 (imp (mem 64 61) (query 86 64 64))) (raw 61 63)))) := by
  let Γ := [fixedAll,query 86 61 63,mem 61 84,restricted]
  have h : Seq Γ restricted := Seq.top.weak.weak.weak
  have m : Seq Γ (mem 61 84) := Seq.top.weak.weak
  have q : Seq Γ (query 86 61 63) := Seq.top.weak
  have t := (Seq.mp.liftTree transitiveStages).mp h
  have a : Seq Γ (imp (mem 61 84) (all 41 (imp (mem 41 61) (mem 41 84)))) :=
    t.first.inst 61 (by decide +kernel)
  have b : Seq Γ (imp (mem 63 85) (all 41 (imp (mem 41 63) (mem 41 85)))) :=
    t.second.inst 63 (by decide +kernel)
  have r : Seq Γ Rel.original := h.first.first.second.second.first
  have f : Seq Γ (all 36 (all 37 (imp (query 86 36 37) (mem 37 85)))) :=
    Rel.fastConvert r.first.second (by decide +kernel)
  have g : Seq Γ (imp (query 86 61 63) (mem 63 85)) :=
    (f.inst 61 (by decide +kernel)).inst 63 (by decide +kernel)
  have p : Seq Γ factors :=
    Seq.pair r (Seq.pair (Seq.pair m (Alpha.convert (a.mp m) (by decide +kernel)))
      (Seq.pair (Alpha.convert (b.mp (g.mp q)) (by decide +kernel))
        (Seq.pair q (Alpha.convert (Seq.top : Seq Γ fixedAll) (by decide +kernel)))))
  let z := Tree.generalize 30 (Tree.generalize 91 Rel.Fixed.byFixation)
  have u : Seq Γ (imp factors ((Rel.Fixed.raw.change 30 61).change 91 63)) :=
    ((Seq.mp.liftTree z).inst 61 (by decide +kernel)).inst 63 (by decide +kernel)
  have d : Seq Γ (raw 61 63) := Rel.Truth.fastAlign (u.mp p) (by decide +kernel)
  exact d.intro.intro.intro.intro.proof

def byFixes : Rule restricted (all 61 (all 63 (imp (conj (mem 61 84)
    (conj (query 86 61 63) (all 64 (imp (mem 64 61) (query 86 64 64))))) (raw 61 63)))) := by
  let p := conj (mem 61 84) (conj (query 86 61 63) fixedAll)
  have h : Seq [p,restricted] p := Seq.top
  have k := (((Seq.mp.liftTree fromFixes).mp Seq.top.weak).mp h.first).mp h.second.first
  have u := Seq.gen 63 (k.mp h.second.second).intro (clearSlots (by decide +kernel))
  exact (Seq.gen 61 u (clearSlots (by decide +kernel))).intro.proof

end LTF.UG1.Include
