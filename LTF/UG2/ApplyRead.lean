import LTF.UG2.AppliedFormula
import LTF.UG2.InternalTests

namespace LTF.UG2.AppliedFormula
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
open Descent (edge)
open Relation (fresh)
open Relativize (rel)

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

private def test := TransferCell.reads 110 111 112 113

def read : Rule (valid 73 106) InternalTests.read := by
  let Γ := [conj (edge 73 60 69) (conj (edge 73 64 67) (conj (edge 73 65 68) (edge 73 62 66))),valid 73 106]
  have h : Seq Γ (valid 73 106) := Seq.top.weak
  have u := raised test (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := (((u.inst 60 (by decide +kernel)).inst 64 (by decide +kernel)).inst 65
    (by decide +kernel)).inst 62 (by decide +kernel)
  have y := (((x.inst 69 (by decide +kernel)).inst 67 (by decide +kernel)).inst 68
    (by decide +kernel)).inst 66 (by decide +kernel)
  have a := (Seq.mp.liftTree y.proof).mp h
  have b := a.mp (Seq.pair Seq.top.first (Seq.pair Seq.top.second.first (Seq.pair Seq.top.second.second.first (Seq.top.second.second.second))))
  have d : Seq Γ (imp (rel D (TransferCell.reads 60 64 65 62))
      (rel 107 (TransferCell.reads 69 67 68 66))) := rename b.first (by decide +kernel)
  have k7 := Seq.gen 68 (Seq.gen 66 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k5 := Seq.gen 69 (Seq.gen 67 k7 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k3 := Seq.gen 65 (Seq.gen 62 k5 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k1 := Seq.gen 60 (Seq.gen 64 k3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact k1.intro.proof

end LTF.UG2.AppliedFormula
