import LTF.RULES.SelfLogicCode
import LTF.RULES.InstFailure

/-! The original checked counterexample is a concrete regression for
the auxiliary reading. The general theorem SelfLogic.selfInstPA
covers all internal codes and indices; this file keeps the original
standard tape and formula unchanged. -/
namespace LTF.RULES.SelfLogicRegression
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (selector)
variable {M : Type} [Ops M] [IsPA M]

theorem family (n : Nat) :
    PA (SelfLogic.validF (.num 0) (.num (InstFailure.family n).code)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [SelfLogic.sat_valid]
  change SelfLogic.Valid (num 0 : N) (num (InstFailure.family n).code)
  rw [InstFailure.familyCode]
  exact SelfLogic.selfInstValid (num 0) (num 1) (atom 4 (num 1) (KFailure.body n))

theorem repaired :
    PA (.and
      (B.prfAt (.num (B.tapeCode InstFailure.tape)) (.num InstFailure.formula.code))
      (SelfLogic.validF (.num 0) (.num InstFailure.formula.code))) :=
  .pair InstFailure.oneLine (family 14)

/-- This identifies the deliberate difference between the auxiliary
reading and the old one; it does not replace the original H6 truth. -/
theorem differentReadings :
    PA (.and
      (.neg (Free.validF selector (.num 0) (.num InstFailure.formula.code)))
      (SelfLogic.validF (.num 0) (.num InstFailure.formula.code))) :=
  .pair InstFailure.counterexamplePA (family 14)

#print axioms family
#print axioms repaired
#print axioms differentReadings
end LTF.RULES.SelfLogicRegression
