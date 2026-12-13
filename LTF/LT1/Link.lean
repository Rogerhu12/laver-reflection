import LTF.LT1.Join
import LTF.LT1.Action
import LTF.LT1.Transport

/-! The T01–T12 projections and the exact H5 consumer.

The incompatibility of W02 with R03 is proved before using T13–T29.
The selected-context consequence also uses E3's interpretation of
the actual query. In particular these deductions do not exhibit
rank stages in a model of the represented context. -/
namespace LTF.LT1
open Laver.Arith LTF.L1
open LTF.Endpoint (r q a)
open LTF.I.Lines (Reading)
open LTF.G.UnitPA.Coded (start)

set_option maxRecDepth 4096

theorem geometry : Geometry where
  action σ ok := ⟨(Certified.table_of_check σ D.Internal.Supply.slots ok).table.laws⟩
  arrival := @Certified.Arrival.arrival

/-- A direct PA test for competing implementations of W02 and R03. -/
theorem selectedConflict (law : Proof r.selected q.law) (late : W02) (cover : R03) :
    Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  selectedConflictAt geometry law late cover

/-- Even permitting an arbitrary joint choice of labels, R03 makes
the order input equivalent to exclusion of the selected context.
The forward direction does not invoke the timing proof. -/
theorem orderCriterion (law : Proof r.selected q.law) (cover : R03) :
    LW.OrderData ↔ Proof r.selected (.neg (.eq (.num 0) (.num 0))) :=
  orderCriterionAt geometry law cover

theorem ranks (late : W02) (cover : R03) : LT2.Ranks Δ :=
  ranksAt geometry late cover

theorem construction (late : W02) (cover : R03) : Top.Construction a R :=
  constructionAt geometry late cover

theorem top (late : W02) (cover : R03) : r.Top q a :=
  assembled geometry late cover

/-- Alternative with the unpadded orbit bound. It uses neither T09
nor the assumption of an independent W02 to get the window. -/
theorem topOfReach (law : Proof r.selected q.law) (bound : Proof r.selected reach) (cover : R03)
    : r.Top q a :=
  top (budgetFromReach law geometry cover bound) cover

/-- Check the field where H5 consumes it, with the same trial and
query throughout. No value of Remaining enters the proof. -/
theorem atHeight (late : W02) (cover : R03)
    (dom : q.Domain r.selected) (fwd : q.Forward r.selected) (rev : q.Reverse r.selected)
    (trim : a.Trim (r.qualified q)) (inc : a.Inclusion (r.qualified q))
    (inv : a.Invariant (r.qualified q)) :
    Proof r.selected (r.level.inst Reading.height) :=
  atHeightWithTables geometry late cover dom fwd rev trim inc inv

example (late : Proof r.selected (Clock.fit start))
    (cover : Proof (r.qualified q) (Rows.cover a)) :
    Proof (a.represented :: r.qualified q) (r.level.inst Reading.height) :=
  top late cover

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