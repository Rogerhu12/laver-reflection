import LTF.UG2.Strict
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
G08–G18 are constructed independently. In particular right absorption
uses only the single-column descent obtained during closure. No field of
Outside is used before the call to assemble. -/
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

def units : Rule ready Stage.units := by
  have h : Seq [ready] ready := Seq.top
  have u := (Seq.mp.liftTree unit).mp h.first.first
  have a := (Seq.mp.liftTree left).mp h
  have t := (Seq.mp.liftTree total).mp h
  have z := (Seq.mp.liftTree Strict.noLoop).mp h
  have d := ((Seq.mp.liftTree Distribution.derive).mp t).mp ((Seq.mp.liftTree readings).mp h)
  exact ((Seq.mp.liftTree Absorption.derive).mp
    (Seq.pair u (Seq.pair a (Seq.pair t (Seq.pair d z))))).intro.proof

/-- All the original graph laws before introducing any of the
    unassigned geometric or arithmetic inputs. -/
def graphs : Rule ready LocalProduct.graphs := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have e := Seq.pair ((Seq.mp.liftTree unit).mp c) ((Seq.mp.liftTree generator).mp c)
  have m := (Seq.mp.liftTree total).mp h
  have v := (Seq.mp.liftTree units).mp h
  have r := (Seq.mp.liftTree readings).mp h
  have b := (Seq.mp.liftTree cover).mp c
  exact (Seq.pair e (Seq.pair m (Seq.pair v (Seq.pair r b)))).intro.proof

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
  units := LTF.UG2.units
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
