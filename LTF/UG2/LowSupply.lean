import LTF.UG2.LowBound
import LTF.UG2.LowTruth
import LTF.UG2.LowRank
import LTF.UG2.AbsoluteCertificate
import LTF.UG2.PieceBound

/-! G14. Choose the two witnesses in the larger stage before reflecting
their common certificate. The carrier formula supplies the right
representative and no product or column is assumed to exist. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (valid layered layer piece carrierData)
open Height (D small)
open Absolute (room)
open Relation (fresh)
set_option maxRecDepth 32768
set_option maxHeartbeats 60000000

def located : Rule layered (imp condition Small.inputs) := by
  let Γ := [condition,layered]
  have h : Seq Γ layered := Seq.top.weak
  have c : Seq Γ condition := Seq.top
  have u : Seq Γ (imp (mem 116 27) (mem 116 D)) :=
    ((Seq.mp.liftTree below).mp h).inst 116 (by decide)
  have t : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (((Seq.mp.liftTree Square.layerFacts).mp h).inst 116 (by decide)).inst 117 (by decide)
  have p : Seq Γ (imp (conj (mem 117 D) (piece 41 117 118)) (mem 118 D)) :=
    (((Seq.mp.liftTree Square.pieceMem).mp h).inst 117 (by decide)).inst 118 (by decide)
  have d := (t.mp c.first).first
  exact (Seq.pair (u.mp c.first.first)
    (Seq.pair d (p.mp (Seq.pair d c.second.second)))).intro.intro.proof

def inLarger : Rule carrierData (imp (Stage.elt 41) (imp condition (Small.existsIn 91))) :=
  assemble ranks truth

def supply : Rule carrierData (imp (room 91) (imp (Stage.elt 41)
    (imp condition (Small.witnesses 91)))) := by
  let Γ := [condition,Stage.elt 41,room 91,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak.weak.weak
  have g : Seq Γ (room 91) := Seq.top.weak.weak
  have l := h.first.first.first.first
  have v := ((Seq.mp.liftTree located).mp l).mp (Seq.top : Seq Γ condition)
  have m := ((Seq.mp.liftTree Absolute.lower).mp (Seq.pair l g)).mp v
  have a := (((Seq.mp.liftTree inLarger).mp h).mp Seq.top.weak).mp Seq.top
  have d : Seq (Small.body 91::Γ) (Small.witnesses 91) :=
    Seq.witness small (Seq.witness 119 (m.weak.mp Seq.top))
  exact ((Height.unpack [small,119] d (by decide +kernel)).intro.mp a).intro.intro.intro.intro.proof

end LTF.UG2.LowProof