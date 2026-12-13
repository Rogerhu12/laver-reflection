import LTF.LT1.Audit
import LTF.E.QualificationPA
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

theorem geometry : Geometry where
  action σ ok := ⟨(E.Coded.PAQuery.table_of_check σ D.Internal.Supply.slots ok).table.laws⟩
  arrival := E.Coded.PAQuery.Arrival.arrival

theorem restrictionLaw : Proof r.selected q.law :=
  q.qualify (E.Coded.make r) (E.Coded.time _) (domainOfTrial (selected_trial r))
    (E.Coded.decision _) (forwardOfTrial (selected_trial r)) (reverseOfTrial (selected_trial r))

/-- A direct PA test for competing implementations of W02 and R03. -/
theorem selectedConflict (late : W02) (cover : R03) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  (Proof.intro (conflict geometry late cover)).mp restrictionLaw

/-- Even permitting an arbitrary joint choice of labels, R03 makes
the order input equivalent to exclusion of the selected context.
The forward direction does not invoke the timing proof. -/
theorem orderCriterion (cover : R03) :
    LW.OrderData ↔ Proof r.selected (.neg (.eq (.num 0) (.num 0))) := by
  constructor
  · rintro ⟨c,choose,ord⟩
    have bad := necessary choose LT3.noOrder ord
    exact (Proof.intro ((Proof.intro bad).mp (representedOfCover geometry cover))).mp restrictionLaw
  · intro h
    exact ⟨P,t01,orderIff.mpr ((h.more q.law).more a.represented)⟩

theorem ranks (late : W02) (cover : R03) : LT2.Ranks Δ where
  labels := t02
  boundary := t03
  history := t04
  natural := t05
  left := t06 geometry late cover
  right := t07 geometry late cover
  omegaBelow := t08 geometry late cover
  order := t09 geometry late cover
  source := t10 geometry late cover
  target := t11 geometry late cover
  maps := t12

theorem construction (late : W02) (cover : R03) :
    Top.Construction a R := LT3.construction t01 (LT2.earlier (ranks late cover))

theorem top (late : W02) (cover : R03) :
    r.Top q a := Top.top a r q (construction late cover) (window late) LT3.t29

/-- Alternative with the unpadded orbit bound. It uses neither T09
nor the assumption of an independent W02 to get the window. -/
theorem topOfReach (bound : Proof r.selected reach) (cover : R03)
    : r.Top q a :=
  top (budgetFromReach restrictionLaw geometry cover bound) cover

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

#check geometry
#check selectedConflict
#check orderCriterion
#check top
#check topOfReach
#check atHeight
#print axioms geometry
#print axioms selectedConflict
#print axioms orderCriterion
#print axioms ranks
#print axioms construction
#print axioms top
#print axioms topOfReach
#print axioms atHeight

end LTF.LT1