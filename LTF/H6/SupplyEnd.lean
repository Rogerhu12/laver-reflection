import LTF.H6.PieceEnd
import LTF.H6.RankFinite
import LTF.D.InternalTrial
import LTF.E.ComparePA

/-! Apply D2 and E3 to this precise trial, without modifying the shared
checker. The observation, representation, simultaneous tuple, two
signed atoms and rank test use the same parameters. -/
namespace LTF.H6.Pieces
open Laver.Arith
open LTF.E.Coded.PAQuery (domainOfTrial forwardOfTrial reverseOfTrial)
open LTF.I.Lines (Reading)
open LTF.I.Direct (independent implementation Recode)
open LTF.B.Raw.ZACode (fixed scheme sepA replA)
open LTF.D.Internal.Supply (hide)

theorem coordinates : I.Coordinates := D.coordinates
theorem supplied : PA I.datum.supply := I.trials coordinates

theorem law : Proof selected q.law :=
  qualify (domainOfTrial trial) (forwardOfTrial trial) (reverseOfTrial trial)

theorem readyAt : Proof selected Route.Observed := (Proof.intro observed).mp law

theorem suffixObservation : Proof (Time.selected r) Route.Observed :=
  Route.observation (domainOfTrial (Time.selectedTrial r))
    (forwardOfTrial (Time.selectedTrial r)) (reverseOfTrial (Time.selectedTrial r))

theorem common : Proof selected (.and Route.Observed
    (.and (hide 8 6 Joint.fields)
      (.and (Free.strictSigned Tower.selector Reading.height)
        (Rank.finiteAt (.var 0))))) :=
  .pair readyAt (.pair (Joint.joint.weak (by intro p h; cases h))
    (.pair ((Free.strictSignedPA _ _).weak (by intro p h; cases h))
      ((Rank.finitePA _).weak (by intro p h; cases h))))

/-- Local interfaces still needed at the implementation. No trial,
coordinate, query, suffix, MP or generalization argument remains. -/
theorem implementationLower
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.imp ltSentence I.reflection) :=
  lower coordinates cover inst dist subst unions powers sep repl
    (domainOfTrial trial) (forwardOfTrial trial) (reverseOfTrial trial) high

example (c : B.UpperInput) (hc : Recode independent implementation) (tape : A.Period.Tape c)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (inst : Origin (Logic.tag 3)) (dist : Origin (Logic.tag 4)) (subst : Origin (Logic.tag 6))
    (unions : ZF.Case (fixed .union)) (powers : ZF.Case (fixed .power))
    (sep : ZF.Case (scheme 7 sepA)) (repl : ZF.Case (scheme 8 replA))
    (high : Proof (Route.Observed :: qualified) (atHeight.inst Reading.height)) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (A.Period.lower (implementationLower cover inst dist subst unions powers sep repl high)
    hc) (A.Period.upper c tape)

#print axioms coordinates
#print axioms supplied
#print axioms law
#print axioms readyAt
#print axioms suffixObservation
#print axioms common
#print axioms implementationLower
end LTF.H6.Pieces
