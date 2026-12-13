import LTF.UG3.ColumnTruth
import LTF.UG3.ImageRanks
import LTF.UG3.ImageTests
import LTF.UG3.Assemble

/-! The restriction argument at the column does not consume either a
    reflection hypothesis or a second choice of the column. -/
namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Interpolation (opened condition witnesses)
open Descent (I)
open Narrow (fresh)
set_option maxRecDepth 16384

def restrictionsAt (g06 : G06.Inputs) (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ready restrictedTests := by
  let Γ := [valid 108 106,ready]
  have h : Seq Γ ready := Seq.top.weak
  have l : Seq Γ layered := h.first.first.first.first.first.first
  have r := ((Seq.mp.liftTree (G06.restrictColumn g06)).mp l).mp Seq.top
  have d := ((Seq.mp.liftTree (Ascent.compareRanks unit units)).mp h).mp Seq.top
  have w := Seq.gen 108 (Seq.pair d r).intro (fresh (by decide +kernel))
  have x := Seq.gen 107 w (fresh (by decide +kernel))
  exact (Seq.gen 106 x (fresh (by decide +kernel))).intro.proof

def certificateExists (g06 : G06.Inputs) (unit : Rule carrierData (Stage.elt I))
    (units : Rule ready Stage.units) : Rule opened (imp condition (existsIn 91)) := by
  have h : Seq [condition,opened] opened := Seq.top.weak
  have a := (Seq.mp.liftTree (restrictionsAt g06 unit units)).mp h.first.first
  exact ((((Seq.mp.liftTree inLarger).mp h).mp Seq.top).mp a).intro.intro.proof

def twoTests := conj absoluteness transport
def atLayer (g06 : G06.Inputs) (unit : Rule carrierData (Stage.elt I))
    (units : Rule ready Stage.units) : Rule opened (imp condition (imp twoTests witnesses)) := by
  let Γ := [twoTests,condition,opened]
  have h : Seq Γ opened := Seq.top.weak.weak
  have d := (Seq.mp.liftTree (restrictionsAt g06 unit units)).mp h.first.first
  exact ((((Seq.mp.liftTree bothWays).mp h).mp Seq.top.weak).mp (Seq.pair d Seq.top)).intro.intro.intro.proof

def reflectionChecks := all 116 (all 117 (all 118 (all Height.i (all Height.B
  (imp condition twoTests)))))

def forAllLayers (g06 : G06.Inputs) (unit : Rule carrierData (Stage.elt I))
    (units : Rule ready Stage.units) : Rule opened (imp reflectionChecks Interpolation.reflected) := by
  let Γ := [condition,reflectionChecks,opened]
  have o : Seq Γ opened := Seq.top.weak.weak
  have s : Seq Γ reflectionChecks := Seq.top.weak
  have m := s.spec.spec.spec.spec.spec.mp Seq.top
  have v := (((Seq.mp.liftTree (atLayer g06 unit units)).mp o).mp Seq.top).mp m
  have b := Seq.gen Height.B v.intro (fresh (by decide +kernel))
  have i := Seq.gen Height.i b (fresh (by decide +kernel))
  have a := Seq.gen 118 i (fresh (by decide +kernel))
  have u := Seq.gen 117 a (fresh (by decide +kernel))
  exact (Seq.gen 116 u (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG3.Small
