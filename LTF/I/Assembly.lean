import LTF.I.Instance
import LTF.I.Selection
import LTF.I.Scan

/-! One deduction for a closed sentence. Neither the ZF tape nor any
choice of intermediate formulas changes the sentence being proved. -/
namespace LTF.I
open Laver.Arith

theorem upperFromZF (c : FixedProof) : PA (.imp reflection ltSentence) :=
  fixedUpper c substituteFixed

theorem assemble (p : Plan)
    (c : FixedProof) (d : Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial) :
    PA (.iff ltSentence (A.Outer.RFN ⟨translation Translate.ordinary, B.prfTE⟩)) :=
  .pair (p.lower d extend zero move tail matrix names initial)
    (upperFromZF c)

end LTF.I
