import LTF.LZ.Pointwise
import LTF.LZ.Transfer
import LTF.Endpoint.Remaining

/-! Check the criterion at the H5 consumer and audit the individual PA proofs. -/
namespace LTF.LZ
open Laver.Arith
open LTF.A.Model
open LTF.L1.ZFStep
open LTF.Endpoint (r q a Remaining)
open LTF.I.Lines
open LTF.F.Internal (skip)
open LTF.B.Raw.ZACode

set_option maxRecDepth 4096

/-- The obstruction applies even if all the other fields are supplied. -/
theorem necessary (h : Remaining) :
    absent .ext ∧ absent .power ∧ absent .infinity :=
  exactCriterion.mp h.zf

example : q = E.Coded.restriction := rfl
example : a.edge = Endpoint.edge := rfl
example : r.truth = Endpoint.Signs.truth := rfl
#check (Remaining.zf : Remaining → Proof r.context
  (.imp (table r.truth).zf (valid r.truth)))
#check (exactCriterion : Proof r.context (.imp (table r.truth).zf (valid r.truth)) ↔
  absent .ext ∧ absent .power ∧ absent .infinity)
#check (pointwise : Proof (frame r) (.iff (skip r.truth) clearAt))
#check (atConsumer : Proof r.context
  (.iff (.imp (table r.truth).zf (valid r.truth)) permittedLine))
#print axioms atConsumer
#print axioms pointwise
#check (scan r : Proof (directLane :: prior r) checked)
#check (horn r : Proof (fixedLane :: prior r) checked)
#check (exclude r : Proof (prior r) (.neg spliceLane))
#check (checkedAt r : Proof (frame r) checked)
#check (emptySet : LiteralCase r .empty)
#check (pairing : LiteralCase r .pair)
#check (unionSet : LiteralCase r .union)
#check (foundation : LiteralCase r .foundation)
#check (separation : Proof (opened r 7 sepA) (beforeClose r))
#check (closeSep : Closure r 7 sepA)
#check (replacement : Proof (opened r 8 replA) (beforeClose r))
#check (closeRepl : Closure r 8 replA)
#check (sepCase : BodyCase r 7 sepA)
#check (replCase : BodyCase r 8 replA)
#check (failsOnEveryTrial : ∀ z : B.ZAx, flag z.form = false →
  Proof [] (.neg (Endpoint.Signs.truth.inst (.num z.form.code))))
example : flag (B.ZAx.form .ext) = false := rfl
example : flag (B.ZAx.form .power) = false := rfl
example : flag (B.ZAx.form .infinity) = false := rfl
#check (Terminal.excludes : r.ZF → ∀ z : B.ZAx, flag z.form = false →
  Proof r.plan.localCtx (.neg (Terminal.oldest z)))
#check Terminal.onExample
#print axioms Terminal.refute
#print axioms Terminal.trialAt
#print axioms Terminal.failure
#print axioms Terminal.witness
#print axioms Terminal.onExample
#print axioms noReflexivity
#print axioms failsOnEveryTrial
#print axioms checkedAt
#print axioms Bottom.isolatedPA
#print axioms Bottom.emptyComparison
#print axioms literalPA
#print axioms notExt
#print axioms notPower
#print axioms notInfinity
#print axioms sepCase
#print axioms replCase
#print axioms exactCriterion
#print axioms necessary
end LTF.LZ
