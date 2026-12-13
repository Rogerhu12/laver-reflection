import LTF.LT1.Link
import Lean

/-! Exact L1 sequents and the consumer of Remaining.top. The only
external inputs for top are W02 and R03. Their incompatibility in
the qualified context is proved separately in Conflict. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.G.UnitPA.Coded (start)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

section
variable (late : Proof r.selected (Clock.fit start)) (cover : Proof (r.qualified q) (Rows.cover a))
example : Proof R (hide 8 6 P) := t01
example : Proof Δ (Top.domain a) := t02
example : Proof Δ (Rows.un 6 a.raw 1) := t03
example : Proof Δ (Top.name a) := t04
example : Proof Δ (Top.natK a) := t05
example : Proof Δ (Top.leftLimit a) := t06 late cover
example : Proof Δ (Top.rightLimit a) := t07 late cover
example : Proof Δ (Top.beyond a) := t08 late cover
example : Proof Δ (Top.ordered a) := t09 late cover
example : Proof Δ (Top.sourceRank a) := t10 late cover
example : Proof Δ (Top.targetRank a) := t11 late cover
example : Proof Δ (Top.functionGraph a) := t12
example :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  top late cover
end

#check (Endpoint.Remaining.top : Endpoint.Remaining → r.Top q a)
#check qualifiedCriterion
#check t06
#check t09
#check t10
#check ranks
#check construction
#check top
#check noCover
#check coverAt
#check shortObstruction
#check coverIffEmpty
#check noReach
#print axioms pathPositive
#print axioms actualVisit
#print axioms impossibleCover
#print axioms noCover
#print axioms emptyOfCover
#print axioms representedOfCover
#print axioms coverAt
#print axioms shortObstruction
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
#print axioms construction
#print axioms top

#print axioms qualifiedCriterion
#print axioms topOfReach
#print axioms selectedConflict
#print axioms orderCriterion
#print axioms atHeight

open Lean in
run_cmd do
  let checked := #[``LTF.LT1.t01, ``LTF.LT1.t02, ``LTF.LT1.t03,
    ``LTF.LT1.t04, ``LTF.LT1.t05, ``LTF.LT1.t06, ``LTF.LT1.t07,
    ``LTF.LT1.t08, ``LTF.LT1.t09, ``LTF.LT1.t10, ``LTF.LT1.t11,
    ``LTF.LT1.t12, ``LTF.LT1.orderIff, ``LTF.LT1.noCover,
    ``LTF.LT1.coverAt, ``LTF.LT1.shortObstruction,
    ``LTF.LT1.coverIffEmpty, ``LTF.LT1.noReach, ``LTF.LT1.budgetFromReach,
    ``LTF.LT1.qualifiedCriterion, ``LTF.LT1.topOfReach,
    ``LTF.LT1.ranks, ``LTF.LT1.selectedConflict, ``LTF.LT1.orderCriterion,
    ``LTF.LT1.construction, ``LTF.LT1.top, ``LTF.LT1.atHeight]
  for decl in checked do
    for ax in (← collectAxioms decl) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"LT1 checked the axiom dependencies of {checked.size} declarations"

end LTF.LT1