import LTF.UG4.Start
import LTF.UG4.Ends
import LTF.UG4.CutEnvelope
import LTF.UG4.Action
import LTF.UG4.Pick
import LTF.UG4.Transport
import LTF.U1.Assembly

namespace LTF.UG4
open LTF.U1 LTF.U1.Geometry
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

/-- The geometry supplied by the other three groups (G01 through G32). -/
structure Earlier where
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
  family : Rule ready (Stage.allColumns ticket)
  chooseG : Rule ready (ex R (ex segments selected))
  record : Rule ticket Height.record
  cleanStep : Rule ticket Guard.guarded
  dirtyStep : Rule ticket Guard.dirty
  interpolate : Rule ticket request
  fill : Rule interpolationBody Height.filled
  agree : Rule interpolationBody Height.compatible
  left : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs)
  row : Rule leftGraphs Stage.row
  bounded : Rule leftGraphs Orbit.bounded
  realized : Rule leftGraphs Orbit.realized
  boundTrans : Rule leftGraphs (transitive A)
  right : Rule leftGraphs (Height.block [Right.U,Right.P] powers)

def geometry (a : Earlier) : Geometry.Inputs where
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
  family := a.family
  chooseG := a.chooseG
  record := a.record
  cleanStep := a.cleanStep
  dirtyStep := a.dirtyStep
  interpolate := a.interpolate
  fill := a.fill
  agree := a.agree
  left := a.left
  row := a.row
  bounded := a.bounded
  realized := a.realized
  boundTrans := a.boundTrans
  right := a.right
  start := start
  below := below
  points := points
  endpoints := endpoints
  diagonalFree := diagonalFree
  cutRows := Cuts.cutRows
  action := action a.generator
  restrictDiagonal := restrictDiagonal
  common := common
  transport := LTF.UG4.transport

def upper (a : Earlier) (p : Arithmetic.OrbitInputs) (d : Arithmetic.CodeInputs) : B.UpperInput :=
  U1.upper (geometry a) p d

end LTF.UG4
