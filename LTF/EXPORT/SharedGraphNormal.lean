import LTF.EXPORT.SharedEnvironment
import LTF.B.FromTape.OperationSyntax

/-! The export-facing arithmetic syntax is the common exact scoped
reading used by the import consumers as well. No second normalizer
or arithmetic proof is maintained here. -/
namespace LTF.EXPORT.Shared.GraphNormal
open LTF.C.Hilbert LTF.C.Hilbert.Formula

abbrev natural := Environment.natural
abbrev entry := LTF.B.FromTape.OperationSyntax.entry
abbrev totalAt := LTF.B.FromTape.OperationSyntax.totalAt
abbrev numeral := LTF.B.FromTape.OperationSyntax.numeral
abbrev successor := LTF.B.FromTape.OperationSyntax.successor
abbrev pairs := LTF.B.FromTape.OperationSyntax.pairs
abbrev initial := LTF.B.FromTape.OperationSyntax.initial
abbrev steps := LTF.B.FromTape.OperationSyntax.steps
abbrev graph := LTF.B.FromTape.OperationSyntax.graph
abbrev addition := LTF.B.FromTape.OperationSyntax.addition
abbrev multiplication := LTF.B.FromTape.OperationSyntax.multiplication
abbrev exponentiation := LTF.B.FromTape.OperationSyntax.exponentiation

variable {m : Nat}

theorem entryEq (f i a : Fin m) :
    fromB (LTF.B.ArithGraph.entry f i a).body = entry m f.val i.val a.val :=
  LTF.B.FromTape.OperationSyntax.entryEq f i a

theorem pairsEq (f y : Fin m) :
    fromB (LTF.B.ArithGraph.pairsOnly f y).body = pairs m f.val y.val :=
  LTF.B.FromTape.OperationSyntax.pairsEq f y

theorem totalEq (f y : Fin m) :
    fromB (LTF.B.ArithGraph.totalSingle f y).body = totalAt m f.val y.val :=
  LTF.B.FromTape.OperationSyntax.totalEq f y

theorem initialEq (base : LTF.B.ArithGraph.Binary) (x f : Fin m) :
    fromB (LTF.B.ArithGraph.starts base x f).body =
      initial m f.val
        (fromB (base (LTF.B.ArithGraph.u₂ x) (Fin.last (m+1))).body) :=
  LTF.B.FromTape.OperationSyntax.initialEq base x f

theorem stepsEq (next : LTF.B.ArithGraph.Ternary) (x y f : Fin m) :
    fromB (LTF.B.ArithGraph.steps next x y f).body =
      steps m f.val y.val
        (fromB (next (LTF.B.ArithGraph.u₄ x)
          (Fin.last (m+2)).castSucc (Fin.last (m+3))).body) :=
  LTF.B.FromTape.OperationSyntax.stepsEq next x y f

theorem graphEq (base : LTF.B.ArithGraph.Binary) (next : LTF.B.ArithGraph.Ternary)
    (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.recursion base next x y z).body =
      graph m x.val y.val z.val
        (fromB (base (LTF.B.ArithGraph.u₃ x) (Fin.last (m+2))).body)
        (fromB (next (LTF.B.ArithGraph.u₄ x.castSucc)
          (Fin.last (m+3)).castSucc (Fin.last (m+4))).body) :=
  LTF.B.FromTape.OperationSyntax.graphEq base next x y z

theorem additionEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.addition x y z).body = addition m x.val y.val z.val :=
  LTF.B.FromTape.OperationSyntax.additionEq x y z

theorem multiplicationEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.multiplication x y z).body = multiplication m x.val y.val z.val :=
  LTF.B.FromTape.OperationSyntax.multiplicationEq x y z

theorem exponentiationEq (x y z : Fin m) :
    fromB (LTF.B.ArithGraph.exponentiation x y z).body = exponentiation m x.val y.val z.val :=
  LTF.B.FromTape.OperationSyntax.exponentiationEq x y z

#print axioms graphEq
#print axioms exponentiationEq
end LTF.EXPORT.Shared.GraphNormal
