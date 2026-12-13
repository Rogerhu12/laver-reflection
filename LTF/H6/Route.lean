import LTF.H6.Joint
import LTF.H6.Special
import LTF.H6.Bypass
import LTF.A.Period

/-! The common application point. No premise demands beginning,
opening, the final matrix, backward transfer, zero level or a
comparison of period matrices. Only the ordinary branch is sent
through the binder consumer. -/
namespace LTF.H6.Route
open Laver.Arith
open LTF.I.Lines (table valid Reading)
open LTF.I.Direct (independent implementation Recode)

theorem special : Bypass.SpecialCase := @Special.payload

def Observed : Form 8 :=
  .and (.ex (.and q.record (.and Endpoint.replies Endpoint.found))) a.represented

theorem observation
    (domain : q.Domain (Time.selected r))
    (forward : q.Forward (Time.selected r))
    (reverse : q.Reverse (Time.selected r)) :
    Proof (Time.selected r) Observed :=
  (Proof.intro ready).mp (Time.qualify r domain forward reverse)

/-- Used for the type test only. A solution of the top instance must
supply its actual PA sign at the checked suffix, with the same m.
Neither transfer on the trial shift nor validity of all K instances
is assumed by the independent regressions. -/
theorem useLines
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (logic : Proof (Time.context r) (.imp (table truth).logic (valid truth)))
    (zf : Proof (Time.context r) (.imp (table truth).zf (valid truth)))
    (domain : q.Domain (Time.selected r))
    (forward : q.Forward (Time.selected r))
    (reverse : q.Reverse (Time.selected r))
    (high : Proof (Observed :: Time.qualified r q) (level.inst Reading.height))
    (major : Proof [] Rules.mpRefs) (introAll : Proof [] Rules.genRefs) :
    PA (.imp ltSentence I.reflection) := by
  have law : Proof (Time.selected r) q.law := Time.qualify r domain forward reverse
  have obs : Proof (Time.qualified r q) Observed := ready
  have top := (Proof.intro ((Proof.intro high).mp obs)).mp law
  exact Bypass.lower special d cover (Time.interpret r logic zf top backAt baseAt
    (Joint.useMP major) (Joint.useGen introAll))

/-- Verify the independent PA target with the single period tape
conversion of A4 and the full arbitrary-proof conversion below. -/
example (c : B.UpperInput) (hc : Recode independent implementation) (tape : A.Period.Tape c)
    (d : I.Coordinates)
    (cover : Proof I.Schedule.bad (.all (.ex r.plan.schedule.batch.cover)))
    (logic : Proof (Time.context r) (.imp (table truth).logic (valid truth)))
    (zf : Proof (Time.context r) (.imp (table truth).zf (valid truth)))
    (domain : q.Domain (Time.selected r))
    (forward : q.Forward (Time.selected r))
    (reverse : q.Reverse (Time.selected r))
    (high : Proof (Observed :: Time.qualified r q) (level.inst Reading.height))
    (major : Proof [] Rules.mpRefs) (introAll : Proof [] Rules.genRefs) :
    PA (.iff LaverReflection.LT LaverReflection.RFN) :=
  .pair (A.Period.lower (useLines d cover logic zf domain forward reverse
    high major introAll) hc) (A.Period.upper c tape)

#print axioms special
#print axioms observation
#print axioms useLines
end LTF.H6.Route
