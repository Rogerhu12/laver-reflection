import LTF.LT2.Limits
import LTF.LT3.Audit
import Lean

/-! Join T13–T19 to LT3 on H5's actual r, q, a. The only local
construction inputs are T01–T12. The incompatibility check records
why this conditional join does not establish a realizable embedding. -/
namespace LTF.LT2
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.D.Internal.Supply (hide)
open LTF.I.Lines (Reading)

set_option maxRecDepth 4096

/-- The preceding group's projections on its single choice of P. -/
structure Ranks (Δ : Context 14) : Prop where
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

theorem earlier {Δ : Context 14} (h : Ranks Δ) : LT3.Earlier Δ :=
  ⟨h.labels, h.boundary, h.history, h.natural, h.left, h.right,
    h.omegaBelow, h.order, h.source, h.target, h.maps, tableProof Δ⟩

abbrev represented := a.represented :: r.qualified q

variable {P : Form 14}

theorem top (choose : Proof represented (hide 8 6 P))
    (h : Ranks (P :: Top.raised represented 6))
    (window : Proof r.selected Endpoint.available) : r.Top q a :=
  LT3.top choose (earlier h) window

/-- Consume the exact field in the selected context without taking
a Remaining record or any proof of its top projection as input. -/
theorem atHeight (choose : Proof represented (hide 8 6 P))
    (h : Ranks (P :: Top.raised represented 6))
    (window : Proof r.selected Endpoint.available)
    (domain : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected) (trim : a.Trim (r.qualified q))
    (inc : a.Inclusion (r.qualified q)) (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) domain (E.Coded.decision _)
    forward reverse (Endpoint.unitRow domain window) trim Endpoint.upward inc inv
    (top choose h window)

theorem obstruction (choose : Proof represented (hide 8 6 P))
    (h : Ranks (P :: Top.raised represented 6)) :
    Proof represented (.neg (.eq (.num 0) (.num 0))) :=
  LT3.incompatible choose (earlier h)

section Check
variable (Δ : Context 14)

example : Proof (Top.width a :: raiseCtx Δ) (hide 15 3 trace) := t13 (Δ := Δ)
example : Proof (trace :: Top.raised (theta Δ) 3) (Top.typedTables a) := t14 (Δ := Δ)
example : Proof (trace :: Top.raised (theta Δ) 3) (Top.syntaxSet a) := t15 (Δ := Δ)
example : Proof (trace :: Top.raised (theta Δ) 3) (Top.sourceTable a) := t16 (Δ := Δ)
example : Proof (trace :: Top.raised (theta Δ) 3) (Top.targetTable a) := t17 (Δ := Δ)
example : Proof (trace :: Top.raised (theta Δ) 3) (Top.agrees a) := t18 (Δ := Δ)
example : Top.TableProof a Δ := tableProof Δ
example : Proof Δ (.all (.imp (Top.width a) (hide 15 3 (Top.tables a)))) := t19 Δ

example (choose : Proof represented (hide 8 6 P))
    (h : Ranks (P :: Top.raised represented 6))
    (window : Proof r.selected Endpoint.available) :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  top choose h window

#check (Endpoint.Remaining.top : Endpoint.Remaining → r.Top q a)
#check (tableProof : ∀ Δ : Context 14, Top.TableProof a Δ)
#check (t19 : ∀ Δ : Context 14, Proof Δ (Top.transfer a))
#check top
#check atHeight
#print axioms t13
#print axioms t14
#print axioms t15
#print axioms t16
#print axioms t17
#print axioms t18
#print axioms t19
#print axioms allTables
#print axioms allWidths
#print axioms diagnostic
#print axioms tableProof
#print axioms earlier
#print axioms top
#print axioms atHeight
#print axioms obstruction

end Check

/- The root audit checks its import closure. Enforce the same whitelist
here for the local proofs and their transitive dependencies. -/
open Lean in
run_cmd do
  let targets := #[``LTF.LT2.t13, ``LTF.LT2.t14, ``LTF.LT2.t15, ``LTF.LT2.t16, ``LTF.LT2.t17, ``LTF.LT2.t18, ``LTF.LT2.t19,
    ``LTF.LT2.tableProof, ``LTF.LT2.allTables, ``LTF.LT2.allWidths, ``LTF.LT2.diagnostic, ``LTF.LT2.earlier,
    ``LTF.LT2.top, ``LTF.LT2.atHeight, ``LTF.LT2.obstruction]
  for decl in targets do
    for ax in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} via {decl}"
  logInfo m!"LT2 checked the axiom dependencies of {targets.size} declarations"

end LTF.LT2
