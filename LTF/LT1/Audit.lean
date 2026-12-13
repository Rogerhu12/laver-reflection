import LTF.LT1.Reach
import LTF.LT3.Run
import LTF.LT3.Decode
import Lean

/-! Check the twelve projections without importing the E3 installer
or any LT2 implementation. The additional parameter is the precise
table-and-visit interface consumed from E3. Link instantiates it
and supplies LT2's truth tables for exactly this Δ. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.G.UnitPA.Coded (start)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

theorem window (late : W02) : Proof r.selected Endpoint.available :=
  Clock.permitted LW.baseTime late LW.cells

/-- The T13–T19 certificate is only consumed after fixing P. -/
theorem allFields (g : Geometry) (late : W02) (cover : R03)
    (truth : Top.TableProof a Δ) : Top.Fields a Δ where
  labels := t02
  boundary := t03
  history := t04
  natural := t05
  left := t06 g late cover
  right := t07 g late cover
  omegaBelow := t08 g late cover
  order := t09 g late cover
  source := t10 g late cover
  target := t11 g late cover
  maps := t12
  truth := truth
  critical := LT3.critical t04 (t10 g late cover)

theorem topAt (g : Geometry) (late : W02) (cover : R03) (truth : Top.TableProof a Δ) :
    r.Top q a :=
  Top.top a r q ⟨P,t01,allFields g late cover truth⟩ (window late) LT3.t29

/-- A direct test for circular dependencies between the other
groups' obligations. Neither T09 nor an order input is assumed. -/
theorem selectedConflictAt (g : Geometry) (law : Proof r.selected q.law)
    (late : W02) (cover : R03) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  (Proof.intro (conflict g late cover)).mp law

/-- This criterion applies to *any* common existential choice.
It does not require that the candidate choose our particular P. -/
theorem orderCriterionAt (g : Geometry) (law : Proof r.selected q.law) (cover : R03) :
    LW.OrderData ↔ Proof r.selected (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · rintro ⟨c,choose,ord⟩
    have bad := necessary choose LT3.noOrder ord
    exact (Proof.intro ((Proof.intro bad).mp (representedOfCover g cover))).mp law
  · intro h
    exact ⟨P,t01,orderIff.mpr ((h.more q.law).more a.represented)⟩

theorem atHeightFrom (g : Geometry) (late : W02) (cover : R03)
    (truth : Top.TableProof a Δ)
    (dom : q.Domain r.selected) (forward : q.Forward r.selected)
    (reverse : q.Reverse r.selected)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) dom (E.Coded.decision _)
    forward reverse (Endpoint.unitRow dom (window late)) trim Endpoint.upward inc inv
    (topAt g late cover truth)

section
variable (g : Geometry) (truth : Top.TableProof a Δ)
variable (late : Proof r.selected (Clock.fit start)) (cover : Proof (r.qualified q) (Rows.cover a))
example : Proof R (hide 8 6 P) := t01
example : Proof Δ (Top.domain a) := t02
example : Proof Δ (Rows.un 6 a.raw 1) := t03
example : Proof Δ (Top.name a) := t04
example : Proof Δ (Top.natK a) := t05
example : Proof Δ (Top.leftLimit a) := t06 g late cover
example : Proof Δ (Top.rightLimit a) := t07 g late cover
example : Proof Δ (Top.beyond a) := t08 g late cover
example : Proof Δ (Top.ordered a) := t09 g late cover
example : Proof Δ (Top.sourceRank a) := t10 g late cover
example : Proof Δ (Top.targetRank a) := t11 g late cover
example : Proof Δ (Top.functionGraph a) := t12
example :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  topAt g late cover truth
end

#check (Endpoint.Remaining.top : Endpoint.Remaining → r.Top q a)
#check allFields
#check topAt
#check noCover
#check coverIffEmpty
#check noReach
#print axioms pathPositive
#print axioms actualVisit
#print axioms impossibleCover
#print axioms noCover
#print axioms emptyOfCover
#print axioms representedOfCover
#print axioms coverIffEmpty
#print axioms noReach
#print axioms budgetFromReach
#print axioms conflict
#print axioms t01
#print axioms t02
#print axioms t03
#print axioms t04
#print axioms t05
#print axioms t06
#print axioms t07
#print axioms t08
#print axioms t09
#print axioms t10
#print axioms t11
#print axioms t12
#print axioms allFields
#print axioms topAt

#print axioms selectedConflictAt
#print axioms orderCriterionAt
#print axioms atHeightFrom

open Lean in
run_cmd do
  let checked := #[``LTF.LT1.t01, ``LTF.LT1.t02, ``LTF.LT1.t03,
    ``LTF.LT1.t04, ``LTF.LT1.t05, ``LTF.LT1.t06, ``LTF.LT1.t07,
    ``LTF.LT1.t08, ``LTF.LT1.t09, ``LTF.LT1.t10, ``LTF.LT1.t11,
    ``LTF.LT1.t12, ``LTF.LT1.orderIff, ``LTF.LT1.noCover,
    ``LTF.LT1.coverIffEmpty, ``LTF.LT1.noReach, ``LTF.LT1.budgetFromReach,
    ``LTF.LT1.selectedConflictAt, ``LTF.LT1.orderCriterionAt,
    ``LTF.LT1.allFields, ``LTF.LT1.topAt, ``LTF.LT1.atHeightFrom]
  for decl in checked do
    for ax in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"LT1 checked the axiom dependencies of {checked.size} declarations"

end LTF.LT1