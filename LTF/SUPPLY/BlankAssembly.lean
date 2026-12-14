import LTF.SUPPLY.BlankReject
import LTF.SUPPLY.NumericInstance

/-! The arithmetic failure hypothesis closes the rejection input.
Only the uniform matrix statement and the eight unchanged H6
implementation fields remain at this consumer. -/
namespace LTF.SUPPLY.Blank
open Laver.Arith
open LTF.H6 LTF.H6.Pieces
open LTF.I.Lines (Reading)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)

theorem inputRejects : RejectionInput := by
  intro N o pa ρ ctx t m b c inst tag
  exact LTF.SUPPLY.Numeric.noAcceptedInstance ρ ctx t m b c inst tag

theorem cover (read : MatrixInput) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  coverOfMatrix read inputRejects

theorem implementationLower
    (read : MatrixInput)
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.imp ltSentence I.reflection) :=
  H6.Pieces.implementationLower (cover read) inst dist subst unions powers sep repl high

#check cover
#check implementationLower
#print axioms inputRejects
#print axioms cover
#print axioms implementationLower
end LTF.SUPPLY.Blank
