import LTF.RULES.SelfInnerAtoms
import LTF.RULES.SelfInnerGen
import LTF.RULES.InstFailure

/-! The unchanged one-line checker counterexample is validated by
the corrected inner reading. Its arbitrary internal universal
wrappers are also valid, unlike the outer-only repair. -/
namespace LTF.RULES.SelfInnerRegression
open Laver.Arith LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (selector names)
open Choice (chart atomT)
variable {M : Type} [Ops M] [IsPA M] {arity : Nat}

theorem family (n : Nat) :
    PA (SelfInner.validF selector (.num 0) (.num (InstFailure.family n).code)) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [SelfInner.sat_valid]
  change SelfInner.Valid (names (num 0 : N)) (chart selector)
    (num (InstFailure.family n).code)
  rw [InstFailure.familyCode]
  exact SelfInner.selfInstValid (num 1) (atom 4 (num 1) (KFailure.body n))

theorem wrapped (n : Nat) (i : Term arity) :
    Proof [] (SelfInner.validF selector (.num 0)
      (atomT 4 i (.num (InstFailure.family n).code))) := by
  apply I.consequence
  intro N _ _ ρ _
  rw [SelfInner.sat_valid,Choice.val_atom]
  change SelfInner.Valid (names (num 0 : N)) (chart selector)
    (atom 4 (val ρ i) (num (InstFailure.family n).code))
  rw [InstFailure.familyCode]
  exact SelfInner.generalizedSelfInst (val ρ i) (num 1)
    (atom 4 (num 1) (KFailure.body n))

theorem repaired :
    PA (.and
      (B.prfAt (.num (B.tapeCode InstFailure.tape)) (.num InstFailure.formula.code))
      (SelfInner.validF selector (.num 0) (.num InstFailure.formula.code))) :=
  .pair InstFailure.oneLine (family 14)

theorem differentReadings :
    PA (.and
      (.neg (Free.validF selector (.num 0) (.num InstFailure.formula.code)))
      (SelfInner.validF selector (.num 0) (.num InstFailure.formula.code))) :=
  .pair InstFailure.counterexamplePA (family 14)

#print axioms wrapped
#print axioms repaired
#print axioms differentReadings
end LTF.RULES.SelfInnerRegression
