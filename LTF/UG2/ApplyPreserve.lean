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

private def test := TransferCell.preserves 110 111

def preserve : Rule (valid 73 106) InternalTests.preserve := by
  let Γ := [conj (edge 73 61 70) (edge 73 65 68),valid 73 106]
  have h : Seq Γ (valid 73 106) := Seq.top.weak
  have u := raised test (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := (((u.inst 61 (by decide +kernel)).inst 65 (by decide +kernel)).inst 65
    (by decide +kernel)).inst 65 (by decide +kernel)
  have y := (((x.inst 70 (by decide +kernel)).inst 68 (by decide +kernel)).inst 68
    (by decide +kernel)).inst 68 (by decide +kernel)
  have a := (Seq.mp.liftTree y.proof).mp h
  have b := a.mp (Seq.pair Seq.top.first (Seq.pair Seq.top.second (Seq.pair Seq.top.second (Seq.top.second))))
  have d : Seq Γ (imp (rel D (TransferCell.preserves 61 65))
      (rel 107 (TransferCell.preserves 70 68))) := rename b.first (by decide +kernel)
  have k3 := Seq.gen 70 (Seq.gen 68 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k1 := Seq.gen 61 (Seq.gen 65 k3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact k1.intro.proof

end LTF.UG2.AppliedFormula
