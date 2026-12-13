import LTF.UG2.LowCuts
import LTF.UG2.LowRepresentative

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/Initial.lean. -/
/-! The first certificate is constructed at the larger level. Its
    bound b is the value of the original column map at d. There is no
    requirement that the truncated graph itself be defined at d. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (small)
open Descent (edge)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt comparisons body existsIn low)

def boundData := conj (edge 108 116 small) (conj (mem small 91) (Small.ordinal small))
def graphData := conj (mem 119 91) (agreesAt 117 108 119)
def need := all 119 (imp (agreesAt 117 108 119) (comparisons 116 119))

def enter : Rule layered (imp condition (imp view (imp boundData
    (imp graphData (imp (comparisons 116 119) (body 91)))))) := by
  let Γ := [comparisons 116 119,graphData,boundData,view,condition,layered]
  have l : Seq Γ layered := Seq.top.weak.weak.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak.weak.weak
  have h : Seq Γ view := Seq.top.weak.weak.weak
  have b : Seq Γ boundData := Seq.top.weak.weak
  have g : Seq Γ graphData := Seq.top.weak
  have a := (((Seq.mp.liftTree cutTests).mp l).mp h.first).mp c.first
  have x := (((Seq.mp.liftTree coverTests).mp l).mp h.first).mp c.first
  have d := ((Seq.mp.liftTree describe).mp g.second).mp h.second
  have v : Seq Γ (Small.level 116 117) := Seq.pair c.second.first c.first.second
  have m : Seq Γ low := Seq.pair v (Seq.pair b.second.second
    (Seq.pair ((x.mp g.second).mp b.first) (Seq.pair (a.mp g.second) (Seq.pair Seq.top d))))
  exact (Seq.pair b.second.first (Seq.pair g.first m)).intro.intro.intro.intro.intro.intro.proof

def withComparisons : Rule layered (imp condition (imp view (imp (ex small boundData)
    (imp (ex 119 graphData) (imp need (existsIn 91)))))) := by
  let Γ := [graphData,boundData,need,ex 119 graphData,ex small boundData,view,condition,layered]
  have l : Seq Γ layered := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak.weak.weak.weak.weak
  have h : Seq Γ view := Seq.top.weak.weak.weak.weak.weak
  have n : Seq Γ need := Seq.top.weak.weak
  have g : Seq Γ graphData := Seq.top
  have d := ((((Seq.mp.liftTree enter).mp l).mp c).mp h).mp Seq.top.weak
  have w : Seq Γ (existsIn 91) := Seq.witness small (Seq.witness 119
    ((d.mp g).mp (n.spec.mp g.second)))
  have x := (Height.unpack [119] w (by decide +kernel)).intro.mp Seq.top.weak.weak
  have y := (Height.unpack [small] x (by decide +kernel)).intro.mp Seq.top.weak.weak
  exact y.intro.intro.intro.intro.intro.intro.proof

end LTF.UG2.LowProof
