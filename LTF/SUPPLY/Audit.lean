import LTF.SUPPLY.Stages
import LTF.SUPPLY.BlankCover
import LTF.SUPPLY.BlankUnroll
import LTF.SUPPLY.NumericGroups
import LTF.SUPPLY.Boolean

namespace LTF.SUPPLY
open Laver.Arith LTF.F.Internal

example : Proof I.Schedule.bad (Stages.live I.datum run) := live

example : Proof I.Schedule.bad
    (Stages.selected (F.Live.offer H6.test) run H6.r.plan.test) := selected

example (h : Proof I.Schedule.bad
    (Stages.missed (F.Live.offer H6.test) run H6.r.plan.test)) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  missed_iff_cover.mp h

example (h : H6.r.plan.Extend) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  extend_iff_cover.mp h

example (neg : Proof I.Schedule.bad (F.Live.emptySign H6.block))
    (stop : Proof I.Schedule.bad (F.Live.noOpening H6.block)) :
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  Blank.coverOfBlank neg stop

#check H6.Pieces.implementationLower
#print axioms extend_iff_cover
end LTF.SUPPLY
