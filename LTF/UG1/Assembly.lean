import LTF.U1.Assembly
import LTF.UG1.Copy
import LTF.UG1.Limit
import LTF.UG1.Levels
import LTF.UG1.Maps
import LTF.UG1.Include
import LTF.UG1.Stage
import LTF.UG1.Exit

/-! Supply G01 through G07 to the existing U1 construction.
The remaining fields retain the original U1 types and order.
The dirty trace obligation remains explicit. -/
namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula

/-- Geometry obligations G08 through G42. -/
structure Remaining where
  pool : Rule Geometry.frame (ex Height.pool Geometry.poolData)
  carrier : Rule Geometry.poolData (Height.block
    [LTF.C.Hilbert.Stage.carrier,Descent.H,Descent.A,Descent.I,LTF.C.Hilbert.Stage.g] Geometry.carrierData)
  unit : Rule Geometry.carrierData (LTF.C.Hilbert.Stage.elt Descent.I)
  generator : Rule Geometry.carrierData (LTF.C.Hilbert.Stage.elt LTF.C.Hilbert.Stage.g)
  cover : Rule Geometry.carrierData LTF.C.Hilbert.Stage.covered
  table : Rule Geometry.carrierData (ex LTF.C.Hilbert.Stage.table Geometry.products)
  closure : Rule Geometry.products Geometry.onCarrier
  single : Rule Geometry.products Geometry.deterministic
  total : Rule Geometry.ready LTF.C.Hilbert.Stage.total
  units : Rule Geometry.ready LTF.C.Hilbert.Stage.units
  readings : Rule Geometry.ready Distribution.readings
  family : Rule Geometry.ready (LTF.C.Hilbert.Stage.allColumns Geometry.ticket)
  chooseG : Rule Geometry.ready (ex Descent.R (ex Height.segments Geometry.selected))
  record : Rule Geometry.ticket Height.record
  cleanStep : Rule Geometry.ticket Guard.guarded
  dirtyStep : Rule Geometry.ticket Guard.dirty
  interpolate : Rule Geometry.ticket Geometry.request
  fill : Rule Geometry.interpolationBody Height.filled
  agree : Rule Geometry.interpolationBody Height.compatible
  left : Rule Geometry.selected (Height.block [Right.L,Orbit.Q,Descent.X] Geometry.leftGraphs)
  row : Rule Geometry.leftGraphs LTF.C.Hilbert.Stage.row
  bounded : Rule Geometry.leftGraphs Orbit.bounded
  realized : Rule Geometry.leftGraphs Orbit.realized
  boundTrans : Rule Geometry.leftGraphs (transitive Descent.A)
  right : Rule Geometry.leftGraphs (Height.block [Right.U,Right.P] Geometry.powers)
  start : Rule Geometry.powers Right.start
  below : Rule Geometry.powers Right.below
  points : Rule Geometry.powers Right.points
  endpoints : Rule Geometry.powers LTF.C.Hilbert.Stage.endpoints
  diagonalFree : Rule Geometry.carrierData Right.diagonalFree
  cutRows : Rule Geometry.powers (ex Diagonal.cuts Geometry.system)
  action : Rule Geometry.system Diagonal.action
  restrictDiagonal : Rule Geometry.system Diagonal.restricts
  common : Rule Geometry.system Diagonal.common
  transport : Rule Geometry.system Diagonal.transport

/-- All seven initial fields are provided by closed Lean declarations
whose values are derivations in the pure ZF calculus. -/
def assemble (rest : Remaining) : Geometry.Inputs where
  copy := LTF.UG1.copy
  limit := LTF.UG1.limit
  levelsAt := LTF.UG1.levelsAt
  maps := LTF.UG1.maps
  includeLevels := LTF.UG1.includeLevels
  restrictMap := LTF.UG1.restrictMap
  exitCut := LTF.UG1.exitCut
  pool := rest.pool
  carrier := rest.carrier
  unit := rest.unit
  generator := rest.generator
  cover := rest.cover
  table := rest.table
  closure := rest.closure
  single := rest.single
  total := rest.total
  units := rest.units
  readings := rest.readings
  family := rest.family
  chooseG := rest.chooseG
  record := rest.record
  cleanStep := rest.cleanStep
  dirtyStep := rest.dirtyStep
  interpolate := rest.interpolate
  fill := rest.fill
  agree := rest.agree
  left := rest.left
  row := rest.row
  bounded := rest.bounded
  realized := rest.realized
  boundTrans := rest.boundTrans
  right := rest.right
  start := rest.start
  below := rest.below
  points := rest.points
  endpoints := rest.endpoints
  diagonalFree := rest.diagonalFree
  cutRows := rest.cutRows
  action := rest.action
  restrictDiagonal := rest.restrictDiagonal
  common := rest.common
  transport := rest.transport

def segment (rest : Remaining) : Checked Direct.segmentInput :=
  Geometry.segment (LTF.UG1.assemble rest)

/-- The geometry suffix and the two arithmetic records remain arguments. -/
def upper (rest : Remaining) (period : Arithmetic.OrbitInputs)
    (digits : Arithmetic.CodeInputs) : B.UpperInput :=
  LTF.U1.upper (LTF.UG1.assemble rest) period digits

end LTF.UG1
