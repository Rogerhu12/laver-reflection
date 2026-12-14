import LTF.JOIN.Audit
import LTF.TRACE.Rank
import LTF.TRACE.Reading
import LTF.UG1.Limit
import LTF.UG1.Stage
import LTF.UG1.Include

/-! The original geometric input to Direct.withTail. The arithmetic
tail stays a separate argument at the next interface. -/
namespace LTF.TRACE
open LTF.C.Hilbert

def geometry : JOIN.GeometryRest where
  limit := UG1.limit
  includeLevels := UG1.includeLevels
  restrictMap := UG1.restrictMap
  readings := readings
  interpolate := atCarrier
  agree := agree

def complete : C2.Geometry.Remaining := JOIN.geometry geometry

def segment : Checked Direct.segmentInput := C2.Geometry.segment complete

theorem segmentPrf :
    B.Prf .zf (code (C2.Geometry.segmentTree complete)) (toB Direct.segmentInput).code = true :=
  C2.Geometry.segmentPrf complete

def upper (d : Checked Direct.readout) : B.UpperInput := Direct.withTail segment d

theorem check (d : Checked Direct.readout) :
    B.check .zf (upper d).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (upper d).correct

theorem pure (d : Checked Direct.readout) : B.uses (upper d).tape = [] :=
  B.pure_uses (B.check_iff.mp (check d)).1

#check geometry
#check segment
#check segmentPrf
#check upper
#print axioms geometry
#print axioms segment
#print axioms segmentPrf
#print axioms check
#print axioms pure
end LTF.TRACE
