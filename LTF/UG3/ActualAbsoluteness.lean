import LTF.UG3.AmbientTests
import LTF.UG3.Comparisons

namespace LTF.UG3.Small
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Interpolation (condition opened)

def absolute (u : Inward.RankInputs) : Rule opened (imp condition absoluteness) :=
  Ambient.assemble u (Inward.checkedComparisons u)

#print axioms absolute
end LTF.UG3.Small
