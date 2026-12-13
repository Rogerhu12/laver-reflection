import LTF.LT1.Reach
import LTF.LT2.Audit
import LTF.LW.Anchor
import LTF.LW.Cells

/-! The T01–T12 projections and the exact H5 consumer.

The incompatibility of W02 with R03 is proved before using T13–T29.
The selected-context consequence also uses E3's interpretation of
the actual query. In particular these deductions do not exhibit
rank stages in a model of the represented context. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.G.UnitPA.Coded (start selected_trial)
open LTF.E.Coded.PAQuery (domainOfTrial forwardOfTrial reverseOfTrial)
open LTF.D.Internal.Supply (hide)

set_option maxRecDepth 4096

theorem restrictionLaw : Proof r.selected q.law :=
  q.qualify (E.Coded.make r) (E.Coded.time _) (domainOfTrial (selected_trial r))
    (E.Coded.decision _) (forwardOfTrial (selected_trial r)) (reverseOfTrial (selected_trial r))

/-- A direct PA test for competing implementations of W02 and R03. -/
theorem selectedConflict (late : W02) (cover : R03) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  (Proof.intro (conflict late cover)).mp restrictionLaw

/-- Even permitting an arbitrary joint choice of labels, R03 makes
the order input equivalent to exclusion of the selected context.
The forward direction does not invoke the timing proof. -/
theorem orderCriterion (cover : R03) :
    LW.OrderData ↔ Proof r.selected (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · rintro ⟨c,choose,ord⟩
    have bad := necessary choose LT3.noOrder ord
    exact (Proof.intro ((Proof.intro bad).mp (representedOfCover cover))).mp restrictionLaw
  · intro h
    exact ⟨P,t01,orderIff.mpr ((h.more q.law).more a.represented)⟩

theorem window (late : W02) : Proof r.selected Endpoint.available :=
  Clock.permitted LW.baseTime late LW.cells

theorem ranks (late : W02) (cover : R03) : LT2.Ranks Δ where
  labels := t02
  boundary := t03
  history := t04
  natural := t05
  left := t06 late cover
  right := t07 late cover
  omegaBelow := t08 late cover
  order := t09 late cover
  source := t10 late cover
  target := t11 late cover
  maps := t12


theorem construction (late : W02) (cover : R03) :
    Top.Construction a R := LT3.construction t01 (LT2.earlier (ranks late cover))

theorem top (late : W02) (cover : R03) :
    r.Top q a := Top.top a r q (construction late cover) (window late) LT3.t29

/-- Alternative with the unpadded orbit bound. It uses neither T09
nor the assumption of an independent W02 to get the window. -/
theorem topOfReach (bound : Proof r.selected reach) (cover : R03)
    : r.Top q a :=
  top (budgetFromReach restrictionLaw cover bound) cover

/-- Check the field where H5 consumes it, with the same trial and
query throughout. No value of Remaining enters the proof. -/
theorem atHeight (late : W02) (cover : R03)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  r.topOfRecord q a (E.Coded.make r) (E.Coded.time _) (domainOfTrial (selected_trial r))
    (E.Coded.decision _) (forwardOfTrial (selected_trial r)) (reverseOfTrial (selected_trial r))
    (Endpoint.unitRow (domainOfTrial (selected_trial r)) (window late))
    trim Endpoint.upward inc inv (top late cover)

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
#check necessary
#check orderIff
#check orderCriterion
#print axioms orderCriterion
#print axioms representedOfCover
#check coverIffEmpty
#check noReach
#check topOfReach
#print axioms coverIffEmpty
#print axioms noReach
#print axioms budgetFromReach
#print axioms topOfReach
#check noCover
#check selectedConflict
#check ranks
#print axioms ranks
#check construction
#check top
#check atHeight
#print axioms necessary
#print axioms orderIff
#print axioms noLeft
#print axioms noRight
#print axioms noBeyond
#print axioms LT3.noOrder
#print axioms LT3.noSource
#print axioms LT3.noTarget
#print axioms pathPositive
#print axioms actualVisit
#print axioms impossibleCover
#print axioms noCover
#print axioms selectedConflict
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
#print axioms atHeight

end LTF.LT1
