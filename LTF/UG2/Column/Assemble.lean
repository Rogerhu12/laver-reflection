/- Adapted for the G14 column construction from LTF/UG3/Assemble.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Adjunction
import LTF.UG2.Column.Motion
import LTF.UG2.Column.RankTransport
import LTF.UG2.Column.Escape
import LTF.UG2.Column.Inheritance
import LTF.UG2.Column.OrdinalImages
import LTF.UG2.Column.Layers

namespace LTF.UG2.Column.Interpolation
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (i F)
open Descent (I)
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
  have c := (Seq.mp.liftTree getCarrier).mp o.first
  have a := (Seq.mp.liftTree Cofinal.derive).mp c.first.first
  have d := (Seq.mp.liftTree Layers.existsLayer).mp c.first.first.first.first
  have t := ((Seq.mp.liftTree crossing).mp o).mp Seq.top
  exact (((((Seq.mp.liftTree raiseSegment).mp o).mp d).mp a).mp t).intro.intro.proof

def choose : Rule opened raised := by
  have h : Seq [opened] opened := Seq.top
  have a := (Seq.mp.liftTree Projection.rankTransport).mp h
  exact (((Seq.mp.liftTree highEnough).mp h).mp a).intro.proof

end LTF.UG2.Column.Interpolation
