import LTF.A.Period

/-! Consumer checks for the fixed period construction. -/
namespace LTF.A.Period.Audit
open Laver.Arith (PA Proof ltSentence)
open Outer (bin fixed single instanceGraph)
open I.Direct (independent implementation Recode)

-- The internal exponent is in slot 3 after opening u. Neither d nor q
-- is required to survive as the independent proof or translation.
example (c : B.UpperInput)
    (h : Proof [] (.imp (I.Scan.packet c).lift
      (.imp (instanceGraph fixed (single (.var 3)) (.var 0))
        (.imp (bin I.fixedBackend.translate (.var 0) (.var 1))
          (.ex (.ex (.and (independent.translate.sub row) (independent.proof.sub row)))))))) :
    PA (.imp LaverReflection.RFN LaverReflection.LT) :=
  Period.upper c h

example : PA (.imp ltSentence I.reflection) → Recode independent implementation →
    PA (.imp LaverReflection.LT LaverReflection.RFN) :=
  Period.lower

example (p : I.Plan) (d : I.Coordinates)
    (extend : p.Extend) (zero : p.Zero) (move : p.Move) (tail : p.Tail)
    (matrix : p.Matrix) (names : p.Names) (initial : p.Initial)
    (hc : Recode independent implementation) (c : B.UpperInput) (t : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  Period.assemble p d extend zero move tail matrix names initial hc c t

-- Use exactly the grouped lower output type, without reconstructing a Plan.
example (impl : PA (.imp ltSentence I.reflection))
    (hc : Recode independent implementation) (c : B.UpperInput) (t : Tape c) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (Period.lower impl hc) (Period.upper c t)

#print axioms Period.upper
#print axioms Period.lower
#print axioms Period.assemble

end LTF.A.Period.Audit
