import LTF.C.GeometryAssembly
import LTF.C.LimitProof
import LTF.C.DiagInspect
import LTF.TRACE.Rank
import LTF.TRACE.Reading
import LTF.UG1.Stage
import LTF.UG1.Include

/-! A closed geometric tape. The C proofs supply the limit and diagonal
tests. The parallel geometric constructions supply the five remaining
fields at the retained seven-field interface. -/
namespace LTF.C.Hilbert.C2.Closed
open Geometry

def geometry : Geometry.Remaining where
  limit := Geometry.LimitProof.build
  includeLevels := LTF.UG1.includeLevels
  restrictMap := LTF.UG1.restrictMap
  readings := LTF.TRACE.readings
  interpolate := LTF.TRACE.atCarrier
  agree := LTF.TRACE.agree
  transport := Geometry.FirstDiagonal.derive DiagInspect.atSeed

def tree : Tree Direct.segmentInput := Geometry.segmentTree geometry
def segment : Checked Direct.segmentInput := Geometry.segment geometry

theorem segmentPrf :
    B.Prf .zf (code tree) (toB Direct.segmentInput).code = true :=
  Geometry.segmentPrf geometry

theorem accepted : B.check .zf segment.val (toB Direct.segmentInput) = true :=
  segment.property

theorem pure : B.uses segment.val = [] :=
  B.pure_uses (B.check_iff.mp accepted).1

def withTail (d : Checked Direct.readout) : B.UpperInput :=
  Direct.withTail segment d

theorem consumer (d : Checked Direct.readout) :
    withTail d = Direct.withTail segment d := rfl

theorem upperCheck (d : Checked Direct.readout) :
    B.check .zf (withTail d).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (withTail d).correct

#check tree
#check segment
#check segmentPrf
#check withTail
#print axioms geometry
#print axioms tree
#print axioms segment
#print axioms segmentPrf
#print axioms accepted
#print axioms pure
#print axioms upperCheck
end LTF.C.Hilbert.C2.Closed
