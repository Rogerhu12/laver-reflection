import LTF.UG1.FixedCore
import LTF.UG1.LimitInput

namespace LTF.UG1.Fixed
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open LTF.U1.Geometry (seed restricted)
open LTF.UG1.Limit (fastRename actual)
set_option maxRecDepth 8192

private def ranks (a b : Nat) :=
  ((conj OpenB.low OpenB.domainStage).change 1 a).change 3 b

private def fromSeed : Rule seed (((context.change 3 84).change 4 85).change 5 86) := by
  have h : Seq [seed] seed := Seq.top
  have r := h.second.first
  have t := Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain)
  have l : Seq [seed] (imp (ranks 82 84) (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree t).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)
  have u : Seq [seed] (imp (ranks 83 85) (Endpoint.trans 85)) :=
    ((Seq.mp.liftTree t).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)
  have x := l.mp (fastRename (Seq.pair r.first r.second.second.second.second.first)
    (by decide +kernel))
  have y := u.mp (fastRename (Seq.pair r.second.first r.second.second.second.second.second)
    (by decide +kernel))
  have e := (Seq.mp.liftTree actual).mp h
  exact (Seq.pair x (Seq.pair y e)).intro.proof

def contextHere : Rule restricted (((context.change 3 84).change 4 85).change 5 86) := by
  have h : Seq [restricted] restricted := Seq.top
  exact ((Seq.mp.liftTree fromSeed).mp h.first.first).intro.proof

end LTF.UG1.Fixed
