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

private def test := RankGrowth.cover 110 111

def cover : Rule (valid 73 106) InternalTests.cover := by
  let Γ := [edge 73 81 84,edge 73 75 78,valid 73 106]
  have h : Seq Γ (valid 73 106) := Seq.top.weak.weak
  have u := raised test (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have x := (((u.inst 75 (by decide +kernel)).inst 81 (by decide +kernel)).inst 81
    (by decide +kernel)).inst 81 (by decide +kernel)
  have y := (((x.inst 78 (by decide +kernel)).inst 84 (by decide +kernel)).inst 84
    (by decide +kernel)).inst 84 (by decide +kernel)
  have a := (Seq.mp.liftTree y.proof).mp h
  have b := a.mp (Seq.pair Seq.top.weak (Seq.pair Seq.top (Seq.pair Seq.top (Seq.top))))
  have d : Seq Γ (imp (rel D (RankGrowth.cover 75 81))
      (rel 107 (RankGrowth.cover 78 84))) := rename b.first (by decide +kernel)
  have k3 := Seq.gen 78 (Seq.gen 84 d.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have k1 := Seq.gen 75 (Seq.gen 81 k3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact k1.intro.proof

end LTF.UG2.AppliedFormula
