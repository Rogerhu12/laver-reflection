import LTF.C.GeometryReduced
import LTF.C.RecognitionEmptyPool
import LTF.C.Complete
import LTF.C.ClosedUpper

/-! Literal checks of the guarded source, the closed local ZF rules,
the closed segment, the reduced input and the original upper tape consumer. -/
namespace LTF.C.Hilbert.C2.Audit
open Formula
open Recognition

example : Height.oldTrace =
    conj (Height.clean 3) (conj (mem Height.F Height.pool) (Height.describes Height.D 3 Height.F)) := rfl

example : Height.recognize = Guard.guarded := rfl

example : Geometry.Rule Geometry.ticket Height.recognize := Geometry.recognize
example : Tree (imp Guard.unguarded (neg (conj (Guard.old 3) Guard.result))) :=
  Junk.contradictionTree
example : Checked (closed (imp Guard.unguarded (neg (conj (Guard.old 3) Guard.result)))) :=
  Junk.regression

example : Geometry.Rule Geometry.seed Geometry.limits := Geometry.LimitProof.build
example : Geometry.Rule Geometry.seed Geometry.FirstDiagonal.tests := DiagInspect.atSeed
example : Geometry.Rule Geometry.system Diagonal.transport :=
  Geometry.FirstDiagonal.derive DiagInspect.atSeed

example : Geometry.Reduced → Geometry.Remaining := Geometry.ofReduced
example : Geometry.Reduced → Checked Direct.segmentInput := Geometry.segmentReduced
example : Geometry.Remaining → Checked Direct.segmentInput := Geometry.segment

example (a : Geometry.Reduced) (d : Checked Direct.readout) :
    Geometry.withReducedTail a d = Direct.withTail (Geometry.segmentReduced a) d := rfl

theorem checkedInput (a : Geometry.Reduced) (d : Checked Direct.readout) :
    B.check .zf (Geometry.withReducedTail a d).tape
      (B.X.upper B.embedding B.sigmaHat) = true :=
  (Geometry.withReducedTail a d).correct


example : Recognition.Rule Guard.unguarded
    (all Height.F (neg (mem Height.F Height.pool))) := Junk.emptyPool
example : Checked
    (closed (imp Guard.unguarded (all Height.F (neg (mem Height.F Height.pool))))) :=
  Junk.emptyPoolChecked

#print axioms Junk.emptyPool
#print axioms Junk.emptyPoolChecked


example : Tree
    (iff Guard.unguarded (all Height.F (neg (mem Height.F Height.pool)))) :=
  Junk.emptyIff
example : Checked (closed
    (iff Guard.unguarded (all Height.F (neg (mem Height.F Height.pool))))) :=
  Junk.emptyIffChecked

#print axioms Junk.emptyIff
#print axioms Junk.emptyIffChecked

example : Tree Direct.segmentInput := Closed.tree
example : Checked Direct.segmentInput := Closed.segment
example : B.UpperInput := Closed.upper
example : B.check .zf Closed.segment.val (toB Direct.segmentInput) = true :=
  Closed.accepted
example : B.uses Closed.segment.val = [] := Closed.pure
example :
    Closed.upper = Direct.withTail Closed.segment LTF.PERIOD.readout := rfl

#print axioms Closed.geometry
#print axioms Closed.tree
#print axioms Closed.segment
#print axioms Closed.accepted
#print axioms Closed.pure
#print axioms Closed.upper
#print axioms Closed.checkedUpper
#print axioms Closed.pureUpper
#print axioms Closed.consume

#print axioms Geometry.recognize
#print axioms Junk.contradictionTree
#print axioms Junk.regression
#print axioms HeightFibres.sourceClean
#print axioms Geometry.LimitProof.build
#print axioms DiagInspect.atSeed
#print axioms Geometry.ofReduced
#print axioms Geometry.reducedCheck
#print axioms Geometry.reducedPure
#print axioms checkedInput
end LTF.C.Hilbert.C2.Audit
