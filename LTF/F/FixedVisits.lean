import LTF.F.AtVisits
import LTF.Endpoint.Fixed

/-! Test F's run and round search against the actual H5 reading. -/
namespace LTF.F.Live
open Laver.Arith LTF.F.Internal LTF.F.Joint.Decode

theorem linkedLive :
    Proof I.Schedule.bad (Stages.live I.datum (run Endpoint.test)) :=
  live Endpoint.test

theorem linkedSelected :
    Proof I.Schedule.bad
      (Stages.selected (offer Endpoint.test) (run Endpoint.test) Endpoint.r.plan.test) :=
  selected Endpoint.test

theorem linkedMissed_iff :
    Proof I.Schedule.bad
      (Stages.missed (offer Endpoint.test) (run Endpoint.test) Endpoint.r.plan.test) ↔
    Proof I.Schedule.bad (.all (.ex Endpoint.r.plan.schedule.batch.cover)) :=
  missed_iff Endpoint.candidate Endpoint.test

example : Endpoint.r = reading Endpoint.candidate (linked Endpoint.extra Endpoint.block)
    Endpoint.Signs.truth Endpoint.Signs.level := rfl

example (h : Proof I.Schedule.bad
    (Stages.missed (offer Endpoint.test) (run Endpoint.test) Endpoint.r.plan.test)) :
    Endpoint.r.plan.Extend :=
  Stages.merge Endpoint.r.plan.schedule.batch (linkedMissed_iff.mp h)

#check linkedLive
#check linkedSelected
#check linkedMissed_iff
#print axioms linkedLive
#print axioms linkedSelected
#print axioms linkedMissed_iff
end LTF.F.Live
