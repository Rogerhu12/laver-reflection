import LTF.I.Integration
import LTF.G.UnitSource

namespace LTF.G.UnitPA.Coded
open Laver.Arith
open LTF.I (datum)
open LTF.I.Lines (Reading)

variable (r : Reading) (fullAt : Form 10) (other : Form 13)
    (lower upper : Form 9) (sim : Form 10)

/-- Expose D's trial in the very slots used by the query. -/
theorem selected_trial : Proof r.selected I.Trial.atTriple.lift.lift.lift := by
  have h : Proof r.plan.localCtx (datum.finalAt r.plan.schedule.diagram).lift :=
    .hyp (.tail _ (.head _))
  have t : Proof r.plan.localCtx I.Trial.atTriple.lift := h.snd.fst.fst
  have u : Proof r.context I.Trial.atTriple.lift.lift := (A.Outer.wk t).more _
  exact (A.Outer.wk (u.more I.Lines.active)).more _

/-- The stronger PA sequent keeps the existential record even after
the comparison with the image. -/
theorem same_record : Proof (r.qualified (q fullAt other)) (data fullAt other).witnessed :=
  (data fullAt other).witness r.selected

/-- The selected trial, the common history with its replies, and the
fact that every admissible record carries this trial. -/
theorem active_row : Proof (r.qualified (q fullAt other))
    (.and I.Trial.atTriple.lift.lift.lift
      (.and (data fullAt other).witnessed (.all (.imp (q fullAt other).record linked)))) :=
  .pair ((selected_trial r).more _)
    (.pair (same_record r fullAt other) (source_in_PA fullAt other _))

/-- No premise asserting the existence of a representative. -/
theorem unit : (levels fullAt other lower upper sim).Unit (r.qualified (q fullAt other)) :=
  (data fullAt other).unit r.selected lower upper sim

/-- The actual call site, with Unit discharged. -/
theorem top
    (make : (q fullAt other).Make r.selected) (time : (q fullAt other).Time r.selected)
    (forward : (q fullAt other).Forward r.selected)
    (trim : (levels fullAt other lower upper sim).Trim (r.qualified (q fullAt other)))
    (wf : (levels fullAt other lower upper sim).WellFounded (r.qualified (q fullAt other)))
    (inc : (levels fullAt other lower upper sim).Inclusion (r.qualified (q fullAt other)))
    (inv : (levels fullAt other lower upper sim).Invariant (r.qualified (q fullAt other)))
    (finish : r.Top (q fullAt other) (levels fullAt other lower upper sim)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord (q fullAt other) (levels fullAt other lower upper sim)
    make time ((data fullAt other).domain _) ((data fullAt other).decision _)
    forward ((data fullAt other).reverse _) (unit r fullAt other lower upper sim)
    trim wf inc inv finish

#check unit
#check same_record
#check selected_trial
#check active_row
#check top
#print axioms unit
#print axioms same_record
#print axioms selected_trial
#print axioms active_row
#print axioms top
end LTF.G.UnitPA.Coded
