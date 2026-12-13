import LTF.LT3.Height
import LTF.LT3.Select
import LTF.LT3.Run
import LTF.LT3.Decode

/-! Consume only T01–T19 and W04 from neighbouring packages. In
particular neither Top.RunProof, Top.Construction, a decoding map nor
the field Remaining.top is a parameter of this assembly. -/
namespace LTF.LT3
open Laver.Arith
open LTF.L1
open LTF.Endpoint (r q a)
open LTF.D.Internal.Supply (hide)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

abbrev R := a.represented :: r.qualified q

structure Earlier (Δ : Context 14) : Prop where
  labels : Proof Δ (Top.domain a)
  boundary : Proof Δ (Rows.un 6 a.raw 1)
  history : Proof Δ (Top.name a)
  natural : Proof Δ (Top.natK a)
  left : Proof Δ (Top.leftLimit a)
  right : Proof Δ (Top.rightLimit a)
  omegaBelow : Proof Δ (Top.beyond a)
  order : Proof Δ (Top.ordered a)
  source : Proof Δ (Top.sourceRank a)
  target : Proof Δ (Top.targetRank a)
  maps : Proof Δ (Top.functionGraph a)
  truth : Top.TableProof a Δ

variable {P : Form 14}

theorem construction (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6)) :
    Top.Construction a R :=
  ⟨P,choose,⟨f.labels,f.boundary,f.history,f.natural,f.left,f.right,f.omegaBelow,
    f.order,f.source,f.target,f.maps,f.truth,critical f.history f.source⟩⟩

theorem t28 (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6)) :
    Proof R (hide 8 6 (Top.body a)) :=
  Top.realize a (construction choose f)

theorem top (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6))
    (window : Proof r.selected Endpoint.available) : r.Top q a :=
  Top.top a r q (construction choose f) window t29

/-- The exact application at the consumer of Remaining.top, with
only the other groups' fields of Remaining in scope. -/
theorem atHeight (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6))
    (window : Proof r.selected Endpoint.available)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (trim : a.Trim (r.qualified q))
    (inc : a.Inclusion (r.qualified q)) (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) trim Endpoint.upward inc inv
    (top choose f window)

theorem incompatible (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6)) :
    Proof R (.neg (.eq (.num 0) (.num 0))) :=
  obstruction (t28 choose f)

section Audit
variable (Δ : Context 14) (hist : Proof Δ (Top.name a)) (rank : Proof Δ (Top.sourceRank a))

example : Proof Δ (hide 14 4 trace) := t20 hist
example : Proof (omegaCtx Δ) (Top.typedRun a) := t21
example : Proof (omegaCtx Δ) (Top.successor a) := t22
example : Proof (omegaCtx Δ) (Top.sequenceGraph a) := t23
example : Proof (omegaCtx Δ) (Top.zeroIndex a) := t24
example : Proof (omegaCtx Δ) (Top.initialEntry a) := t25 rank
example : Proof (omegaCtx Δ) (Top.moved a) := t26 rank
example : Proof (omegaCtx Δ) (Top.iteration a) := t27
example : Proof Δ (hide 14 4 (Top.run a)) := Top.criticalPart a (critical hist rank)

example : Proof r.selected (.imp (.and Clock.visit (hide 8 6 (Top.body a)))
    (r.level.inst Reading.height)) := t29

example (choose : Proof R (hide 8 6 P)) (f : Earlier (P :: Top.raised R 6))
    (window : Proof r.selected Endpoint.available) :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  top choose f window

#check (Endpoint.Remaining.top : Endpoint.Remaining → r.Top q a)
#check (Endpoint.Remaining.window : Endpoint.Remaining → Proof r.selected Clock.visit)
#check t28
#check t29
#check top
#print axioms Mask.fromCode
#print axioms Mask.noHolds
#print axioms rejectReading
#print axioms highReading
#print axioms selectCode
#print axioms common
#print axioms empty
#print axioms noEquality
#print axioms interpretAt
#print axioms noOrder
#print axioms noSource
#print axioms noTarget
#print axioms noEntry
#print axioms noMove
#print axioms rejectRun
#print axioms rejectBody
#print axioms traceAt
#print axioms zeroLength
#print axioms runIff
#print axioms t20
#print axioms t21
#print axioms t22
#print axioms t23
#print axioms t24
#print axioms t25
#print axioms t26
#print axioms t27
#print axioms t28
#print axioms t29
#print axioms top
#print axioms atHeight
#print axioms incompatible

end Audit
end LTF.LT3
