import LTF.F.PathOnly
import LTF.Endpoint.Remaining

/-! Check the exact Extend consumer without introducing a new reading. -/
namespace LTF.F.Live
open Laver.Arith LTF.F.Internal

theorem linkedExtend_iff :
    LTF.Endpoint.r.plan.Extend ↔
    Proof I.Schedule.bad
      (Stages.missed (offer LTF.Endpoint.test) (run LTF.Endpoint.test)
        LTF.Endpoint.r.plan.test) := by
  rw [linkedMissed_iff]
  let p := LTF.Endpoint.r.plan
  exact ⟨fun h => p.schedule.batch.allPrefixes p.items p.start h,
    fun h => Stages.merge p.schedule.batch h⟩

theorem linkedExtend_iff_once :
    LTF.Endpoint.r.plan.Extend ↔ Proof I.Schedule.bad Names.once :=
  linkedExtend_iff.trans Names.missed_iff_once

theorem linkedPointsOfOnce (h : Proof I.Schedule.bad Names.once) :
    Proof I.Schedule.bad (Stages.points (run LTF.Endpoint.test) LTF.Endpoint.r.plan.test) :=
  Stages.every Joint.order (offer LTF.Endpoint.test) (run LTF.Endpoint.test)
    LTF.Endpoint.r.plan.test linkedSelected (Names.missed_iff_once.mpr h)

theorem cover_iff_path :
    Proof I.Schedule.bad (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover)) ↔
    Proof I.Schedule.bad Names.pathOnly :=
  linkedMissed_iff.symm.trans Names.missed_iff_path

#check (LTF.Endpoint.Remaining.cover : LTF.Endpoint.Remaining →
  Proof I.Schedule.bad (.all (.ex LTF.Endpoint.r.plan.schedule.batch.cover)))

example (h : LTF.Endpoint.Remaining) : Proof I.Schedule.bad Names.pathOnly :=
  cover_iff_path.mp h.cover

example (h : Proof I.Schedule.bad Names.pathOnly) : LTF.Endpoint.r.plan.Extend :=
  Stages.merge LTF.Endpoint.r.plan.schedule.batch (cover_iff_path.mpr h)

#check cover_iff_path
#print axioms cover_iff_path
#check linkedExtend_iff
#check linkedExtend_iff_once
#print axioms linkedExtend_iff
#print axioms linkedExtend_iff_once
#print axioms linkedPointsOfOnce
end LTF.F.Live
