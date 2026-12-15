import LTF.UG3.ComparisonTests
import LTF.UG3.Bundles

namespace LTF.UG3.Inward
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1

def checkedComparisons (u : RankInputs) : Rule TruthBound.stage
    (imp CodeClosure.above (imp (mem 64 200) (imp (mem 119 200)
      (sameIn 200 (Small.comparisons 64 119))))) :=
  Comparison.checked u inside74 (elem74 u) (truth68 u)

end LTF.UG3.Inward
