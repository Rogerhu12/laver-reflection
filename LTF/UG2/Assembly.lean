import LTF.UG2.Pool
import LTF.UG2.Carrier
import LTF.UG2.Generators
import LTF.UG2.Product
import LTF.UG2.Table
import LTF.UG2.Function
import LTF.UG2.Absorption
import LTF.UG2.TransferReading
import LTF.U1.Assembly

/-! The remaining fields are exactly G01–G07 and G19–G42.
Only the six fields used in the guarded descent enter the right unit
proof. The original dirty branch of recognition is passed to U1
unchanged and does not occur in any G08–G18 construction. -/
namespace LTF.UG2
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

structure Outside where
  copy : U1.Geometry.Copy
  limit : Rule seed limits
  levelsAt : Rule (conj seed limits) (Height.block [30,91] layered)
  maps : Rule layered (Height.block [92,53] restricted)
  includeLevels : Rule restricted inclusion
  restrictMap : Rule restricted elementarity
  exitCut : Rule restricted (escapes 53)
  family : Rule ready (Stage.allColumns ticket)
  chooseG : Rule ready (ex R (ex segments selected))
  record : Rule ticket Height.record
  cleanStep : Rule ticket U1.Guard.guarded
  dirtyStep : Rule ticket U1.Guard.dirty
  interpolate : Rule ticket request
  fill : Rule interpolationBody Height.filled
  agree : Rule interpolationBody Height.compatible
  left : Rule selected (Height.block [Right.L,Orbit.Q,X] leftGraphs)
  row : Rule leftGraphs Stage.row
  bounded : Rule leftGraphs Orbit.bounded
  realized : Rule leftGraphs Orbit.realized
  boundTrans : Rule leftGraphs (transitive A)
  right : Rule leftGraphs (Height.block [Right.U,Right.P] powers)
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

def left : Rule ready Absorption.left := Absorption.leftRule unit leftUnit

def readings : Rule ready Distribution.readings := readingsFrom total left

def units (d : GuardedDrop.Inputs) : Rule ready Stage.units :=
  Absorption.units d unit cover total left readings

def Outside.drop (a : Outside) : GuardedDrop.Inputs :=
  ⟨a.family,a.record,a.cleanStep,a.interpolate,a.fill,a.agree⟩

def assemble (a : Outside) : U1.Geometry.Inputs where
  copy := a.copy
  limit := a.limit
  levelsAt := a.levelsAt
  maps := a.maps
  includeLevels := a.includeLevels
  restrictMap := a.restrictMap
  exitCut := a.exitCut
  pool := LTF.UG2.pool
  carrier := LTF.UG2.carrier
  unit := LTF.UG2.unit
  generator := LTF.UG2.generator
  cover := LTF.UG2.cover
  table := LTF.UG2.table
  closure := LTF.UG2.closure
  single := LTF.UG2.single
  total := LTF.UG2.total
  units := LTF.UG2.units a.drop
  readings := LTF.UG2.readings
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

def upper (a : Outside) (p : U1.Arithmetic.OrbitInputs) (c : U1.Arithmetic.CodeInputs) :
    B.UpperInput := U1.upper (assemble a) p c

end LTF.UG2
