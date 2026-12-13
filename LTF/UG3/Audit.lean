import LTF.I.Assembly
import LTF.UG3.FixedCodes
import LTF.UG3.Interpolate
import LTF.U1.Assembly
import LTF.UG3.Guarded
import LTF.UG3.Bridge
import LTF.UG3.Left
import LTF.UG3.Realized
import LTF.UG3.Columns

/-! Check each constructed input against the corresponding projection
    of U1. The remaining structure contains only the other groups'
    original fields. The legacy G23 input occurs only at that boundary. -/
namespace LTF.UG3.Audit
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Stage (elt g)
open Descent (A H I R X)
open Height (segments)

/- For integration with UG1 the declarations defining the types are
   Inward.RankInputs and G06.Inputs. Their fields in order correspond to

   • UG1.Absolute.Local.pairs, UG1.Absolute.Local.entries,
     UG1.Absolute.Local.mapsAbs, UG1.Absolute.tupleIn
   • UG1.Rel.realize UG1.Rel.satisfaction, UG1.Rel.supply,
     UG1.Rel.relativize, UG1.Rel.compareTuples.

   These are external ZF sequents. The G24 proof instantiates them at
   the right column, at the lower and higher cuts and at the image.
   No step in the construction uses a proof of the entire upper tape.
   The C2 boundary is checked by Corrected.columns before assembling
   the historical, unguarded consumer. -/
structure Derived where
  family : Rule ready (Stage.allColumns ticket)
  chooseG : Rule ready (ex R (ex segments selected))
  record : Rule ticket Height.record
  cleanStep : Rule ticket Guard.guarded
  interpolate : Rule ticket request
  fill : Rule interpolationBody Height.filled
  agree : Rule interpolationBody Height.compatible
  left : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs)
  row : Rule leftGraphs Stage.row
  bounded : Rule leftGraphs Orbit.bounded
  realized : Rule leftGraphs Orbit.realized
  boundTrans : Rule leftGraphs (transitive A)
  right : Rule leftGraphs (Height.block [Right.U,Right.P] powers)

private def fieldOf {α : Type} (_ : Geometry.Inputs → α) (x : α) : α := x

def derive (u : Inward.RankInputs) (v : G06.Inputs)
    (unit : Rule carrierData (elt I)) (generator : Rule carrierData (elt g))
    (cover : Rule carrierData Stage.covered) (total : Rule ready Stage.total)
    (units : Rule ready Stage.units) : Derived where
  family := fieldOf Geometry.Inputs.family (UG3.Columns.family total)
  chooseG := fieldOf Geometry.Inputs.chooseG (UG3.Columns.chooseG total generator)
  record := fieldOf Geometry.Inputs.record (UG3.record)
  cleanStep := fieldOf Geometry.Inputs.cleanStep (UG3.cleanStep)
  interpolate := fieldOf Geometry.Inputs.interpolate (UG3.interpolate u v unit units)
  fill := fieldOf Geometry.Inputs.fill (UG3.fill unit units)
  agree := fieldOf Geometry.Inputs.agree (UG3.agree)
  left := fieldOf Geometry.Inputs.left (UG3.left generator total)
  row := fieldOf Geometry.Inputs.row (UG3.row)
  bounded := fieldOf Geometry.Inputs.bounded (UG3.bounded)
  realized := fieldOf Geometry.Inputs.realized (UG3.realized generator cover total)
  boundTrans := fieldOf Geometry.Inputs.boundTrans (UG3.boundTrans)
  right := fieldOf Geometry.Inputs.right (UG3.right generator total)

/-- Exactly the other projections of the geometry record on 7bc3d0b.
    On that revision the old G23 premise still occurs in U1.upper.
    Corrected.columns tests the C2 use independently of this premise. -/
structure Remaining where
  copy : Copy
  limit : Rule seed limits
  levelsAt : Rule (conj seed limits) (Height.block [30,91] layered)
  maps : Rule layered (Height.block [92,53] restricted)
  includeLevels : Rule restricted inclusion
  restrictMap : Rule restricted elementarity
  exitCut : Rule restricted (escapes 53)
  pool : Rule frame (ex Height.pool poolData)
  carrier : Rule poolData (Height.block [Stage.carrier,H,A,I,g] carrierData)
  unit : Rule carrierData (elt I)
  generator : Rule carrierData (elt g)
  cover : Rule carrierData Stage.covered
  table : Rule carrierData (ex Stage.table products)
  closure : Rule products onCarrier
  single : Rule products deterministic
  total : Rule ready Stage.total
  units : Rule ready Stage.units
  readings : Rule ready Distribution.readings
  dirtyStep : Rule ticket Guard.dirty
  start : Rule powers Right.start
  below : Rule powers Right.below
  points : Rule powers Right.points
  endpoints : Rule powers Stage.endpoints
  diagonalFree : Rule carrierData Right.diagonalFree
  cutRows : Rule powers (ex Diagonal.cuts system)
  action : Rule system Diagonal.action
  restrictDiagonal : Rule system Diagonal.restricts
  common : Rule system Diagonal.common
  transport : Rule system Diagonal.transport

def geometry (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining) : Geometry.Inputs :=
  let d := derive u v a.unit a.generator a.cover a.total a.units
  {
    copy := a.copy
    limit := a.limit
    levelsAt := a.levelsAt
    maps := a.maps
    includeLevels := a.includeLevels
    restrictMap := a.restrictMap
    exitCut := a.exitCut
    pool := a.pool
    carrier := a.carrier
    unit := a.unit
    generator := a.generator
    cover := a.cover
    table := a.table
    closure := a.closure
    single := a.single
    total := a.total
    units := a.units
    readings := a.readings
    family := d.family
    chooseG := d.chooseG
    record := d.record
    cleanStep := d.cleanStep
    dirtyStep := a.dirtyStep
    interpolate := d.interpolate
    fill := d.fill
    agree := d.agree
    left := d.left
    row := d.row
    bounded := d.bounded
    realized := d.realized
    boundTrans := d.boundTrans
    right := d.right
    start := a.start
    below := a.below
    points := a.points
    endpoints := a.endpoints
    diagonalFree := a.diagonalFree
    cutRows := a.cutRows
    action := a.action
    restrictDiagonal := a.restrictDiagonal
    common := a.common
    transport := a.transport
  }

def consumer (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining)
    (period : Arithmetic.OrbitInputs) (digits : Arithmetic.CodeInputs) : B.UpperInput :=
  U1.upper (geometry u v a) period digits

theorem checked (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining)
    (period : Arithmetic.OrbitInputs) (digits : Arithmetic.CodeInputs) :
    B.check .zf (consumer u v a period digits).tape (B.X.upper B.embedding B.sigmaHat) = true :=
  (consumer u v a period digits).correct

example (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining)
    (period : Arithmetic.OrbitInputs) (digits : Arithmetic.CodeInputs) :
    consumer u v a period digits =
      Direct.withTail (Geometry.segment (geometry u v a)) (Arithmetic.readout period digits) := rfl

open Laver.Arith in
theorem consume (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining)
    (period : Arithmetic.OrbitInputs) (digits : Arithmetic.CodeInputs) :
    PA (.imp LTF.I.reflection ltSentence) :=
  LTF.I.upperFromZF (show LTF.I.FixedProof from ⟨consumer u v a period digits⟩)

section
variable (u : Inward.RankInputs) (v : G06.Inputs) (a : Remaining)
example : (geometry u v a).family = (derive u v a.unit a.generator a.cover a.total a.units).family := rfl
example : (geometry u v a).chooseG = (derive u v a.unit a.generator a.cover a.total a.units).chooseG := rfl
example : (geometry u v a).record = (derive u v a.unit a.generator a.cover a.total a.units).record := rfl
example : (geometry u v a).cleanStep = (derive u v a.unit a.generator a.cover a.total a.units).cleanStep := rfl
example : (geometry u v a).interpolate = (derive u v a.unit a.generator a.cover a.total a.units).interpolate := rfl
example : (geometry u v a).fill = (derive u v a.unit a.generator a.cover a.total a.units).fill := rfl
example : (geometry u v a).agree = (derive u v a.unit a.generator a.cover a.total a.units).agree := rfl
example : (geometry u v a).left = (derive u v a.unit a.generator a.cover a.total a.units).left := rfl
example : (geometry u v a).row = (derive u v a.unit a.generator a.cover a.total a.units).row := rfl
example : (geometry u v a).bounded = (derive u v a.unit a.generator a.cover a.total a.units).bounded := rfl
example : (geometry u v a).realized = (derive u v a.unit a.generator a.cover a.total a.units).realized := rfl
example : (geometry u v a).boundTrans = (derive u v a.unit a.generator a.cover a.total a.units).boundTrans := rfl
example : (geometry u v a).right = (derive u v a.unit a.generator a.cover a.total a.units).right := rfl
end

#print axioms CodeFix.fixed
#check UG3.interpolate
#print axioms UG3.interpolate
#print axioms Corrected.columns
example : Rule ticket Guard.guarded := UG3.cleanStep
example : Rule ticket Corrected.recognize := UG3.cleanStep
example : Rule interpolationBody Corrected.oldTrace := Corrected.old
#check derive
#check Corrected.simultaneous
#check Corrected.retain
#print axioms derive
#print axioms consumer
#print axioms checked
#print axioms consume
#print axioms Corrected.guardedAt
#print axioms Corrected.simultaneous
#print axioms Corrected.retain

end LTF.UG3.Audit
