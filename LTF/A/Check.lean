import LTF.A.TruthEquation
import LTF.A.SubstituteFixed
import LTF.A.UniqueGraph
import LTF.A.Internal

/-! Closed interface checks. No external generator or interpretation is assumed. -/
namespace LTF.A
open Laver.Arith (PA sigma)

example : PA Outer.TruthEquation := Outer.truthEquation

example : PA (.all (.iff
    (Outer.truth (.num sigmaBlock.code) (Outer.single (.var 0))) sigma)) :=
  Outer.truthEquation

example : PA (.all (.ex
    (Outer.instanceGraph Outer.fixed (Outer.single (.var 1)) (.var 0)))) :=
  Outer.substituteFixed

#check Model.completeness
#check Model.holds_iff
#check Outer.matrixLaw
#check Outer.truthEquation
#check Outer.substituteFixed
#check Outer.instance_functional
#check Outer.upper_of_generated
#print axioms Model.completeness
#print axioms Model.holds_iff
#print axioms Outer.matrixLaw
#print axioms Outer.truthEquation
#print axioms Outer.substituteFixed
#print axioms Outer.instance_functional
#print axioms Outer.upper_of_generated

end LTF.A
