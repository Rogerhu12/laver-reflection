import LTF.TRACE.Segment

/-! Exact checks of the geometric tape and its direct consumer. -/
namespace LTF.TRACE.Check
open LTF.C.Hilbert

example : Checked Direct.segmentInput := TRACE.segment

theorem accepted : B.check .zf TRACE.segment.val (toB Direct.segmentInput) = true :=
  TRACE.segment.property

theorem pure : B.uses TRACE.segment.val = [] :=
  B.pure_uses (B.check_iff.mp accepted).1

example : Checked Direct.readout → B.UpperInput := Direct.withTail TRACE.segment

example (d : Checked Direct.readout) :
    TRACE.upper d = Direct.withTail TRACE.segment d := rfl

#print axioms TRACE.segment
#print axioms accepted
#print axioms pure
end LTF.TRACE.Check
