import LTF.DESCENT.Code

/-! The family of signed inputs selected before taking the quotient. -/
namespace LTF.DESCENT.Trial
open LTF.A.Model LTF.B.HeadCheck LTF.B.Raw.ZACode
variable {M : Type} [Ops M] [IsPA M]

def program (a : B.Raw.A) (q z : M) := Runs a (pair z q) (num 1)

def Source (q z : M) :=
  program (fixed .empty) q z ∨ program (fixed .pair) q z ∨
  program (fixed .infinity) q z ∨ program (fixed .union) q z ∨
  program (scheme 7 sepA) q z ∨ program (scheme 8 replA) q z

end LTF.DESCENT.Trial
