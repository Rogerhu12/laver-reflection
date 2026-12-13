import LTF.E.Tests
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
end LTF.E
