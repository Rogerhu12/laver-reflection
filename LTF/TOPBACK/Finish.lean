import LTF.TOPBACK.Joint
import LTF.IMPORT.Closed
import LTF.EXPORT.Assembly

/-! Both implications are derivations in the first-order calculus.
The sole remaining premise produces a joint receipt on each rejected
ordinary input of a failed trial. -/
namespace LTF.TOPBACK
open Laver.Arith

theorem finish (supply : Supply) :
    PA (Form.iff LaverReflection.LT LaverReflection.RFN) :=
  Proof.pair (IMPORT.lower (lower supply)) EXPORT.upper

#check finish
#print axioms finish
end LTF.TOPBACK
