import LTF.UG3.Motion
import LTF.UG3.RankTransport
import LTF.UG3.Escape
import LTF.UG3.Inheritance
import LTF.UG3.OrdinalImages
import LTF.UG3.Layers

/-! Composition at the exact interpolation target. The outstanding
    tests are object-language formulas under the original binders.
    This module does not supply Geometry.Inputs.interpolate yet. -/
namespace LTF.UG3.Interpolation
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (i F)
open Descent (I)
open Narrow (fresh)
set_option maxRecDepth 8192

def bounds : Rule opened imageBound := by
  have o : Seq [opened] opened := Seq.top
  exact (((Seq.mp.liftTree boundAtSource).mp o).mp
    ((Seq.mp.liftTree sendsOrdinals).mp o)).intro.proof

def crossing : Rule opened (imp Fix.rankTransport threshold) := by
  let Γ := [Fix.rankTransport,opened]
  have o : Seq Γ opened := Seq.top.weak
  have f := o.second.second.first.second.first.first
  have b := (Seq.mp.liftTree bounds).mp o
  have d := (Seq.mp.liftTree Cross.eventual).mp
    (Seq.pair o.first (Seq.pair o.second.first (Seq.pair f b)))
  have v := ((Seq.mp.liftTree Fix.motion).mp o).mp Seq.top
  exact (d.mp v).intro.intro.proof

def highEnough : Rule opened (imp Fix.rankTransport raised) := by
  let Γ := [Fix.rankTransport,opened]
  have o : Seq Γ opened := Seq.top.weak
  have c := (Seq.mp.liftTree ticketCarrier).mp o.first
  have a := (Seq.mp.liftTree Cofinal.derive).mp c.first.first
  have d := (Seq.mp.liftTree Layers.existsLayer).mp c.first.first.first.first
  have t := ((Seq.mp.liftTree crossing).mp o).mp Seq.top
  exact (((((Seq.mp.liftTree raiseSegment).mp o).mp d).mp a).mp t).intro.intro.proof

def atSource (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule opened (imp reflected required) := by
  have h : Seq [opened] opened := Seq.top
  have v := (Seq.mp.liftTree (Projection.rankTransport unit units)).mp h
  have r := ((Seq.mp.liftTree highEnough).mp h).mp v
  have b := (Seq.mp.liftTree bounds).mp h
  have s := ((Seq.mp.liftTree combine).mp h).mp b
  exact ((s.weak.mp Seq.top).mp r.weak).intro.intro.proof

def tests := all 1 (all 3 (all F (all 107 (all 108 (all 115 (imp opened reflected))))))

def afterTests (unit : Rule carrierData (Stage.elt I)) (units : Rule ready Stage.units) :
    Rule ticket (imp tests request) := by
  let Γ := [opened,Height.source,tests,ticket]
  have h : Seq Γ opened := Seq.top
  have z : Seq Γ tests := Seq.top.weak.weak
  have m := z.spec.spec.spec.spec.spec.spec.mp h
  have u := ((Seq.mp.liftTree (atSource unit units)).mp h).mp m
  have t : Seq [Height.source,tests,ticket] ticket := Seq.top.weak.weak
  have b := ((Seq.mp.liftTree openSource).mp t).spec.spec.mp Seq.top
  have k := (Height.unpack openingNames u (by decide +kernel)).intro.mp b
  have v := Seq.gen 3 k.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 v (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG3.Interpolation
