import LTF.C.GeometryAssembly
import LTF.C.DiagInspect
import LTF.C.OverlapImages

/-! Retain the seven-field interface used by JOIN and TRACE.
The smaller C-only input supplies the closed limit and diagonal proofs. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
set_option maxRecDepth 8192

structure Reduced where
  includeLevels : Rule restricted inclusion
  restrictMap : Rule restricted elementarity
  readings : Rule ready Distribution.readings
  interpolate : Rule Before.input Before.needed
  transferCuts : Rule carrierData Overlap.laws

def ofReduced (a : Reduced) : Remaining where
  limit := LimitProof.build
  includeLevels := a.includeLevels
  restrictMap := a.restrictMap
  readings := a.readings
  interpolate := a.interpolate
  agree := Overlap.agree a.transferCuts
  transport := FirstDiagonal.derive DiagInspect.atSeed

def segmentReduced (a : Reduced) : Checked Direct.segmentInput :=
  segment (ofReduced a)

def withReducedTail (a : Reduced) (d : Checked Direct.readout) : B.UpperInput :=
  withTail (ofReduced a) d

theorem reducedCheck (a : Reduced) :
    B.check .zf (segmentReduced a).val (toB Direct.segmentInput) = true :=
  (segmentReduced a).property

theorem reducedPure (a : Reduced) : B.uses (segmentReduced a).val = [] :=
  B.pure_uses (B.check_iff.mp (reducedCheck a)).1

#check ofReduced
#check segmentReduced
#check withReducedTail
#print axioms ofReduced
#print axioms segmentReduced
#print axioms reducedCheck
#print axioms reducedPure
end LTF.C.Hilbert.C2.Geometry
