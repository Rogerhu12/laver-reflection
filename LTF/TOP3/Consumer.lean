import LTF.TOP3.High
import LTF.SUPPLY.OutputClosed

/-! T3-R. Use the exact checked consumer with its height premise
in the equivalent exclusion form proved for the selected segment.
This is a conditional implication and supplies no exclusion proof. -/
namespace LTF.TOP3
open Laver.Arith
open LTF.H6 LTF.H6.Pieces
open LTF.B.Raw.ZACode (fixed scheme sepA replA)

theorem lowerOfExclusion
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (excluded : Proof Pieces.selected (.neg (.eq (.num 0) (.num 0)))) :
    PA (.imp ltSentence I.reflection) :=
  SUPPLY.Output.implementationLower inst dist subst unions powers sep repl
    (High.high_iff.mpr excluded)

#check lowerOfExclusion
#print axioms lowerOfExclusion
end LTF.TOP3
