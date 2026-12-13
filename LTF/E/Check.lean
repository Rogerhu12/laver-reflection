import LTF.E.Total
import LTF.E.Decode

namespace LTF.E
#check Test.wide
#check Test.edge
#check command_test
#check instance_clash
#print axioms Test.wide
#print axioms Test.edge
#print axioms command_test
#print axioms instance_clash
#check abstraction
#print axioms compress
#print axioms abstraction
#print axioms Slots.backOrder
#print axioms Slots.replaceRowAfter
#print axioms bridgeForward
#print axioms bridgeReverse
#print axioms read_move
#print axioms read_back
#print axioms read_fixed_after
#print axioms read_mono
#print axioms forward_clash
#print axioms Reverse.walkAt
#print axioms read_conflict_at
#print axioms Signs.Evaluation.dual
#print axioms Signs.Walk.eight
#print axioms Signs.Links.dual
#print axioms Signs.Links.cross
#check fixed_record
#check restrictionGraph
#check trialGraph
#check trialRestriction
#check History.qualification
#check Transfer.graphOfTrials
#check Transfer.outputs
#print axioms SlotOrder.liftInput
#print axioms Window.fromRead
#print axioms Window.fromRefusal
#print axioms Horizon.fresh
#print axioms Horizon.query
#print axioms Qualified.direct
#print axioms Qualified.inverse
#print axioms sync_full
#print axioms fixed_record
#print axioms restrictionGraph
#print axioms trialGraph
#print axioms trialRestriction
#print axioms History.qualification
#print axioms Transfer.Presentation.decode
#print axioms Transfer.graphOfTrials
#print axioms Transfer.comprehension
#print axioms Transfer.outputs

example (k : Nat) : lastIndex k 8 = k + 158 := by
  unfold lastIndex distance
  omega

example : qualifiedIndex 2 8 = 162 := by decide

example (k : Nat) : answerIndex k 8 = k + 147 := by
  unfold answerIndex distance
  omega

end LTF.E
