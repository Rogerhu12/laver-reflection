import LTF.B.FromTape.GraphCompare
import LTF.B.FromTape.IterateLow

namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem addCompare : Compared (Translate.Graph.addZ (M := M)) B.ArithGraph.addition :=
  compareFromTrees B.ArithGraph.addition GraphTemplate.add
    Iterate.Low.forward Iterate.Low.reverse Iterate.Low.natural

#check addCompare
#print axioms addCompare
end LTF.B.FromTape.Witness.Walk.Binary
