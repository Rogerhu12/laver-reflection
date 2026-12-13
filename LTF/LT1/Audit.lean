import LTF.LT1.Reach
import LTF.LT3.Run
import LTF.LT3.Decode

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

end LTF.LT1