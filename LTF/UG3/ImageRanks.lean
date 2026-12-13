import LTF.UG3.AgreeRanks
import LTF.UG3.Need

/-! Image of any small limit rank. The target graph comes from the
actual value of the comparison map on a bounded rank history. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Projection (fresh)
open RankRule (H)
open Descent (I)
set_option maxRecDepth 8192

private def history (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp original (ex 66 strong)) := by
  let Γ := [original,ready]
  have h : Seq Γ ready := Seq.top.weak
  have l : Seq Γ layered := h.first.first.first.first.first.first
  have p : Seq Γ original := Seq.top
  have x : Seq Γ (layer 61 62) := Seq.pair p.first p.second.first.second
  have u := ((Seq.mp.liftTree find).mp ((Seq.mp.liftTree Square.fromLayered).mp l)).mp x
  have a := (Seq.mp.liftTree (construct unit units)).mp h
  have v : Seq Γ (ex 66 strong) := by
    apply Seq.obtainEx u _ (fresh (by decide +kernel)) (by decide)
    have t : Seq (lookup::Γ) lookup := Seq.top
    exact ((a.weak.mp t.first).mp p.first.weak).mp t.second
  exact v.intro.intro.proof

private def compare : Rule layered (imp (valid 108 106) (imp original
    (imp strong (Narrow.level 70 73)))) := by
  let Γ := [strong,original,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak
  have o : Seq Γ original := Seq.top.weak
  have r := (Seq.mp.liftTree initial).mp o
  have m := (((((Seq.mp.liftTree send).mp h).mp v).mp Seq.top).mp r).mp o.second.second
  have a := (((Seq.mp.liftTree identify).mp h).mp v).mp o
  have y := (Seq.mp.liftTree conclude).mp v
  have t : Seq Γ (Narrow.level 70 73) := by
    apply Seq.obtainEx m _ (fresh (by decide +kernel)) (by decide)
    exact (y.weak.mp (a.weak.mp Seq.top)).mp Seq.top
  exact t.intro.intro.intro.intro.proof

private def relocated := all 61 (all 62 (all 70 (all 73 (imp original (Narrow.level 70 73)))))

def compareRanks (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp (valid 108 106) Small.rankImages) := by
  let Γ := [original,valid 108 106,ready]
  have h : Seq Γ ready := Seq.top.weak.weak
  have l : Seq Γ layered := h.first.first.first.first.first.first
  have t := ((Seq.mp.liftTree (history unit units)).mp h).mp Seq.top
  have u := (((Seq.mp.liftTree compare).mp l).mp Seq.top.weak).mp Seq.top
  have y : Seq Γ (Narrow.level 70 73) := by
    apply Seq.obtainEx t _ (fresh (by decide +kernel)) (by decide)
    exact u.weak.mp Seq.top
  have w := Seq.gen 73 y.intro (fresh (by decide +kernel))
  have w := Seq.gen 70 w (fresh (by decide +kernel))
  have w := Seq.gen 62 w (fresh (by decide +kernel))
  have w := Seq.gen 61 w (fresh (by decide +kernel))
  exact ((Seq.mp.liftTree (Alpha.sound 2 relocated Small.rankImages
    (by decide +kernel))).mp w).intro.intro.proof

end LTF.UG3.Ascent

namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Descent (I)
set_option maxRecDepth 8192

def usingTruth (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready (imp (valid 108 106) (imp Interpolation.condition
      (imp restrictionTruth need))) := by
  let Γ := [Interpolation.condition,valid 108 106,ready]
  have h : Seq Γ ready := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have l : Seq Γ layered := h.first.first.first.first.first.first
  have a := ((Seq.mp.liftTree (Ascent.compareRanks unit units)).mp h).mp v
  have b := (((Seq.mp.liftTree fromRestrictions).mp l).mp v).mp Seq.top
  exact (b.mp a).intro.intro.intro.proof

end LTF.UG3.Small
