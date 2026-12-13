import LTF.U1.Assembly
import LTF.UG3.Guarded
import LTF.UG3.Bridge
import LTF.UG3.Left
import LTF.UG3.Realized
import LTF.UG3.Columns

/-! Check each constructed input against the corresponding projection
    of U1. No geometry record is an argument of 'derive'. The example
    at the end separately tests the consumer on a supplied record. -/
namespace LTF.UG3.Audit
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Stage (elt g)
open Descent (A I R X)
open Height (segments)

structure Derived where
  family : Rule ready (Stage.allColumns ticket)
  chooseG : Rule ready (ex R (ex segments selected))
  record : Rule ticket Height.record
  cleanStep : Rule ticket Guard.guarded
  fill : Rule interpolationBody Height.filled
  agree : Rule interpolationBody Height.compatible
  left : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs)
  row : Rule leftGraphs Stage.row
  bounded : Rule leftGraphs Orbit.bounded
  realized : Rule leftGraphs Orbit.realized
  boundTrans : Rule leftGraphs (transitive A)
  right : Rule leftGraphs (Height.block [Right.U,Right.P] powers)

private def fieldOf {α : Type} (_ : Geometry.Inputs → α) (x : α) : α := x

def derive (unit : Rule carrierData (elt I)) (generator : Rule carrierData (elt g))
    (cover : Rule carrierData Stage.covered) (total : Rule ready Stage.total)
    (units : Rule ready Stage.units) : Derived where
  family := fieldOf Geometry.Inputs.family (UG3.Columns.family total)
  chooseG := fieldOf Geometry.Inputs.chooseG (UG3.Columns.chooseG total generator)
  record := fieldOf Geometry.Inputs.record (UG3.record)
  cleanStep := fieldOf Geometry.Inputs.cleanStep (UG3.cleanStep)
  fill := fieldOf Geometry.Inputs.fill (UG3.fill unit units)
  agree := fieldOf Geometry.Inputs.agree (UG3.agree)
  left := fieldOf Geometry.Inputs.left (UG3.left generator total)
  row := fieldOf Geometry.Inputs.row (UG3.row)
  bounded := fieldOf Geometry.Inputs.bounded (UG3.bounded)
  realized := fieldOf Geometry.Inputs.realized (UG3.realized generator cover total)
  boundTrans := fieldOf Geometry.Inputs.boundTrans (UG3.boundTrans)
  right := fieldOf Geometry.Inputs.right (UG3.right generator total)

/-- A regression at the consumer, separate from the leaf proofs. The
    unedited U1 record still includes the obstructed dirty projection. -/
def consumer (a : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
    (digits : Arithmetic.CodeInputs) : B.UpperInput := by
  let d := derive a.unit a.generator a.cover a.total a.units
  exact U1.upper { a with
    family := d.family
    chooseG := d.chooseG
    record := d.record
    cleanStep := d.cleanStep
    fill := d.fill
    agree := d.agree
    left := d.left
    row := d.row
    bounded := d.bounded
    realized := d.realized
    boundTrans := d.boundTrans
    right := d.right } period digits

theorem checked (a : Geometry.Inputs) (period : Arithmetic.OrbitInputs)
    (digits : Arithmetic.CodeInputs) :
    B.check .zf (consumer a period digits).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (consumer a period digits).correct

example : Rule ticket Guard.guarded := UG3.cleanStep
example : Rule ticket Corrected.recognize := UG3.cleanStep
example : Rule interpolationBody Corrected.oldTrace := Corrected.old
#check derive
#check Corrected.simultaneous
#check Corrected.retain
#print axioms derive
#print axioms consumer
#print axioms checked
#print axioms Corrected.guardedAt
#print axioms Corrected.simultaneous
#print axioms Corrected.retain

end LTF.UG3.Audit
