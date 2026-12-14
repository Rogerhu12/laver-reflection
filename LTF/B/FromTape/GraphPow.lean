import LTF.B.FromTape.GraphCompare
import LTF.B.FromTape.IteratePowLow

namespace LTF.B.FromTape.Witness.Walk.Binary
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

theorem powCompare : Compared (Translate.Graph.powZ (M := M)) B.ArithGraph.exponentiation :=
  compareFromTrees B.ArithGraph.exponentiation GraphTemplate.pow
    Iterate.PowLow.forward Iterate.PowLow.reverse Iterate.PowLow.natural

#check powCompare
#print axioms powCompare
end LTF.B.FromTape.Witness.Walk.Binary
