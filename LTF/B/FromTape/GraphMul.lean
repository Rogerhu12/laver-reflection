import LTF.B.FromTape.GraphCompare
import LTF.B.FromTape.IterateMulLow

namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem mulCompare : Compared (Translate.Graph.mulZ (M := M)) B.ArithGraph.multiplication :=
  compareFromTrees B.ArithGraph.multiplication GraphTemplate.mul
    Iterate.MulLow.forward Iterate.MulLow.reverse Iterate.MulLow.natural

#check mulCompare
#print axioms mulCompare
end LTF.B.FromTape.Witness.Walk.Binary
