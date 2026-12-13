import LTF.F.AtVisits
import LTF.Endpoint.Fixed

/-! Test F's run and round search against the actual H5 reading. -/
namespace LTF.F.Live
open Laver.Arith LTF.F.Internal LTF.F.Joint.Decode

theorem linkedLive :
    Proof I.Schedule.bad (Stages.live I.datum (run LTF.Endpoint.test)) :=
  live LTF.Endpoint.test

theorem linkedSelected :
    Proof I.Schedule.bad
      (Stages.selected (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) :=
  selected LTF.Endpoint.test

theorem linkedMissed_iff :
    Proof I.Schedule.bad
      (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) ↔
    Proof I.Schedule.bad (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover)) :=
  missed_iff LTF.Endpoint.candidate LTF.Endpoint.test

example : LTF.Endpoint.r = reading LTF.Endpoint.candidate (linked LTF.Endpoint.extra LTF.Endpoint.block)
    LTF.Endpoint.Signs.truth LTF.Endpoint.Signs.level := rfl

example (h : Proof I.Schedule.bad
    (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test)) :
    LTF.Endpoint.r.plan.Extend :=
  Stages.merge LTF.Endpoint.r.plan.schedule.batch (linkedMissed_iff.mp h)

#check linkedLive
#check linkedSelected
#check linkedMissed_iff
#print axioms linkedLive
#print axioms linkedSelected
#print axioms linkedMissed_iff
end LTF.F.Live
