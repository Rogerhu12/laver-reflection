import LTF.F.EndCheck
import LTF.H6.SupplyEnd

/-! The fixed H6 reading receives the internal F2 stage construction.
The witnesses remain simultaneous at each requested length. -/
namespace LTF.SUPPLY
open Laver.Arith LTF.F.Internal

def run : Form 8 := F.Live.run H6.test

theorem live : Proof I.Schedule.bad (Stages.live I.datum run) :=
  F.Live.live H6.test

theorem selected : Proof I.Schedule.bad
    (Stages.selected (F.Live.offer H6.test) run H6.r.plan.test) :=
  F.Live.selected H6.test

theorem missed_iff_cover :
    Proof I.Schedule.bad
      (Stages.missed (F.Live.offer H6.test) run H6.r.plan.test) ↔
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  F.Live.missed_iff H6.candidate H6.test

theorem extend_iff_cover :
    H6.r.plan.Extend ↔
    Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover)) :=
  ⟨fun h => H6.r.plan.schedule.batch.allPrefixes H6.r.plan.items H6.r.plan.start h,
    fun h => Stages.merge H6.r.plan.schedule.batch h⟩

theorem emptyNecessary
    (h : Proof I.Schedule.bad (.all (.ex H6.r.plan.schedule.batch.cover))) :
    Proof I.Schedule.bad (F.Live.emptySign H6.block) :=
  F.Live.emptyNecessary H6.candidate H6.extra H6.block h

#print axioms live
#print axioms selected
#print axioms missed_iff_cover
#print axioms emptyNecessary
end LTF.SUPPLY
