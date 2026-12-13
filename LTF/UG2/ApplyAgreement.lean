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

private def test := TransferCell.same 110 111 112

def agreement : Rule (valid 73 106) InternalTests.agreement := by
  let Γ := [conj (edge 73 81 84) (conj (edge 73 82 85) (edge 73 83 86)),valid 73 106]
  have h : Seq Γ (valid 73 106) := Seq.top.weak
  have u := raised test (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := (((u.inst 81 (by decide +kernel)).inst 82 (by decide +kernel)).inst 83
    (by decide +kernel)).inst 83 (by decide +kernel)
  have y := (((x.inst 84 (by decide +kernel)).inst 85 (by decide +kernel)).inst 86
    (by decide +kernel)).inst 86 (by decide +kernel)
  have a := (Seq.mp.liftTree y.proof).mp h
  have b := a.mp (Seq.pair Seq.top.first (Seq.pair Seq.top.second.first (Seq.pair Seq.top.second.second (Seq.top.second.second))))
  have d : Seq Γ (imp (rel D (TransferCell.same 81 82 83))
      (rel 107 (TransferCell.same 84 85 86))) := rename b.first (by decide +kernel)
  have k5 := Seq.gen 85 (Seq.gen 86 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k3 := Seq.gen 83 (Seq.gen 84 k5 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k1 := Seq.gen 81 (Seq.gen 82 k3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact k1.intro.proof

end LTF.UG2.AppliedFormula
