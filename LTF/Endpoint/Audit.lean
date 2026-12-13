import LTF.Endpoint.Remaining
import LTF.G.CodedUnit

/-! Type tests at the consumers. The examples also check the precise
dependencies shared across the calls. No new endpoint is declared. -/
namespace LTF.Endpoint
open Laver.Arith
open LTF.F.Internal
open LTF.F.Joint.Decode (groups readBlock semanticCtx)
open LTF.I.Direct (Recode independent implementation)

set_option maxRecDepth 4096

example : r = F.Joint.Decode.reading candidate (F.Joint.Decode.linked extra block)
    Signs.truth Signs.level := rfl
example : q = E.Coded.restriction := rfl
example : q.len = Laver.Arith.next (.var 4) := rfl
example : a.copy = (G.UnitPA.Coded.data E.Coded.fullAt E.Coded.readAt).copy := rfl
example : a.edge = edge := rfl
example : r.plan.test = groups test := rfl

#check (Remaining.c : Remaining → B.UpperInput)
#check (Remaining.d : Remaining → PA D.Internal.Supply.dataSentence)
#check (Remaining.cover : Remaining →
  Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))

example (h : Remaining) : PA (.imp I.reflection ltSentence) := I.upperFromZF ⟨h.c⟩
example (h : Remaining) : PA I.datum.supply := I.trials h.d
example (h : Remaining) : r.plan.Extend := Stages.merge r.plan.schedule.batch h.cover

-- An independently supplied schedule is used only to prove the fixed cover.
example (p : Form 5) (run : Form 8)
    (live : Proof I.Schedule.bad (Stages.live I.datum run))
    (yes : Proof I.Schedule.bad (Stages.selected p run (groups test)))
    (no : Proof I.Schedule.bad (Stages.missed p run (groups test))) :
    Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)) :=
  F.Joint.Decode.simultaneous candidate (groups test) run live
    (Stages.every F.Joint.order p run (groups test) yes no)

#check (Remaining.beginning : Remaining → Proof (semanticCtx Signs.truth) (Block.beginBlock block))
#check (Remaining.one : Remaining → Proof (semanticCtx Signs.truth) (Block.openBinder block))
#check (Remaining.endAt : Remaining → Proof (semanticCtx Signs.truth) (Block.matrix block))

example (h : Remaining) : r.Read :=
  readBlock candidate extra block Signs.truth Signs.level h.beginning h.one h.endAt

#check (Remaining.domain : Remaining → Proof (q.timed r.selected) q.inputs)
#check (Remaining.forward : Remaining → Proof (q.guard :: q.ready r.selected) (.neg (.neg q.read)))
#check (Remaining.reverse : Remaining → Proof (q.read :: q.ready r.selected) (.neg q.opposite))
#check (Remaining.window : Remaining → Proof r.selected (.ex permitted))

example (h : Remaining) : Proof r.selected
    (.and I.Trial.atTriple.lift.lift.lift
      (.and (.eq q.len (Laver.Arith.next (Laver.Arith.next (.add (.var 7) (.var 6)))))
        (.ex timing))) :=
  .pair (G.UnitPA.Coded.selected_trial r) (.pair trialLength (timingNeeded h.window))

example (h : Remaining) : Proof r.selected q.law :=
  E.Coded.qualify r h.domain h.forward h.reverse
example (h : Remaining) : Proof (r.qualified q)
    (.ex (.and q.record (.and replies (.and found row)))) :=
  sameRecord h.domain h.window
example (h : Remaining) : a.Unit (r.qualified q) := unitRow h.domain h.window

#check (Remaining.trim : Remaining → Proof (r.qualified q) a.slice)
#check (Remaining.inc : Remaining → Proof (r.qualified q) a.preserves)
#check (Remaining.inv : Remaining → Proof (r.qualified q) a.invariant)
#check (Remaining.top : Remaining → Proof (a.represented :: r.qualified q)
  (r.level.inst I.Lines.Reading.height))

example (h : Remaining) : Proof r.selected (r.level.inst I.Lines.Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) h.domain (E.Coded.decision _)
    h.forward h.reverse (unitRow h.domain h.window) h.trim upward h.inc h.inv h.top

#check (Remaining.logic : Remaining → Proof r.context
  (.imp (I.Lines.table r.truth).logic (I.Lines.valid r.truth)))
#check (Remaining.zf : Remaining → Proof r.context
  (.imp (I.Lines.table r.truth).zf (I.Lines.valid r.truth)))
#check (Remaining.down : Remaining → Proof r.selected (G.Derivation.backward r.level))
#check (Remaining.mp : Remaining → Proof r.context
  (.imp (I.Lines.table r.truth).mp (I.Lines.valid r.truth)))
#check (Remaining.gen : Remaining → Proof r.context
  (.imp (I.Lines.table r.truth).gen (I.Lines.valid r.truth)))

example (h : Remaining) :
    Proof r.selected (r.level.inst I.Lines.Reading.height) →
    r.Base → r.Read → r.plan.Matrix :=
  fun top base rd => r.readMatrix B.classify h.logic h.zf top h.down base h.mp h.gen rd

#check (Remaining.hc : Remaining → Recode independent implementation)
#check (Remaining.ic : Remaining → Recode implementation independent)

example (h : Remaining) :
    I.target ↔ PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  I.Direct.target_iff H.formation H.substitution h.hc H.readTruth
    A.Direct.formation A.Direct.substitution h.ic H.readTruthRev

#check (endpoint : Remaining → Laver.Arith.PA (.iff LaverReflection.LT LaverReflection.RFN))
#print axioms trialLength
#print axioms timingNeeded
#print axioms sameRecord
#print axioms upward
#print axioms endpoint
end LTF.Endpoint
