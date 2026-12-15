import LTF.UG1.LimitTransfer
import LTF.UG1.LimitInduction
import LTF.UG1.LimitEndpoints
import LTF.UG1.LimitOrdinal
import LTF.UG1.LimitTuple

namespace LTF.UG1
open LTF.U1
open LTF.U1.Geometry (seed limits)

/-- G02. Nonempty limit ordinals at the two final cuts. The penultimate
strict inclusion puts the actual ordinal of natural numbers in γ. -/
def limit : Rule seed limits :=
  Limit.assemble (Limit.fromTruth Limit.getSupply Limit.getThree)
    Limit.prepare Limit.along Limit.endpoints Limit.finish

end LTF.UG1
