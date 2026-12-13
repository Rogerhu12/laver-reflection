import LTF.E.Tests
import LTF.E.Signs
import LTF.E.ReaderLaws
import LTF.E.Reverse
import LTF.E.Compression
import LTF.E.Rows
import LTF.E.Geometry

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
end LTF.E
