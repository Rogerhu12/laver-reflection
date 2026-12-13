import LTF.UG4.Start
import LTF.UG4.Ends
import LTF.UG4.CutEnvelope
import LTF.UG4.Action
import LTF.UG4.Pick
import LTF.UG4.Transport
import LTF.U1.Assembly

/-!
# G33–G42 and the upper tape

The construction uses the prefix through k, including k = 0. The
value of the full sequence just beyond the prefix is still available
in the proof of the first diagonal. The action proof applies the
product law to the generator using exactly G11. Its two directions
use one ordered pair in one image of a chosen restriction. The rank
comparison in Comparison and Layers handles independently presented
rank graphs by internal Foundation.

## Subgoals and incremental line budgets

G41 was split at the common-cut interface. The local sequents are
* G41a `Common.assemble`, which joins the row, the cut and the image (130)
* G41b `Slice.derive`, separation and the size bound in the source (200)
* G41c `RankRow.derive`, the hierarchy through the chosen successor (175)
* G41d `Pick.derive`, a single level for the unordered pair (175)

G42 was split at the two evaluations in `Transfer.fromTests` and the
two equivalent shapes in `Transfer.Shape.fromShapes`. Budgets include
the helpers used in each step.
* G42a `Transfer.transport` applies elementarity on the actual map (250)
* G42b `Transfer.assignment` constructs an assignment of length three (250)
* G42c `Transfer.Shape.diagonal` and `earlier` read the diagonal pair (250)
* G42d `Transfer.Syntax.project` extracts the internal Tarski rules (160)
* G42e `repNeg` and `repImp` preserve a representation under connectives (160)
* G42f `readAtom` and its instances evaluate actual tuple entries (200)
* G42g `Update.derive` constructs the graph with one slot replaced (260)
* G42h `slot20`, `slot21`, `slot23` and their patch rules retain the other slots (210)
* G42i `repAll` uses arbitrary updates in each of the two domains (160)
* G42j `hitCode`, `absenceCode`, `observeHit`, `observeAbsence` and
  `UG4.transport` use one common code per test in the two truth graphs (260)

All names in the formulas are syntactic slots. Earlier retains the
upstream G23 interface from U1, including its documented obstruction.
The ten proofs below do not use G23. The final consumption check in
UG4.Audit is conditional on the earlier geometry and the two arithmetic
packages.
-/

namespace LTF.UG4
open LTF.U1 LTF.U1.Geometry
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

/-- The critical-point step uses just the G11 carrier proof from
outside UG4. In particular, it has no old-trace premise. -/
def critical (gen : Rule carrierData (elt g)) : Rule system Stage.criticalData := by
  have h : Seq [system] system := Seq.top
  have p := h.first
  have c : Seq [system] carrierData := p.first.first.first.first.first.first
  have d : Rule system Diagonal.localLaws := both (action gen)
    (both LTF.UG4.restrictDiagonal (both LTF.UG4.common LTF.UG4.transport))
  exact (Seq.pair ((Seq.mp.liftTree LTF.UG4.diagonalFree).mp c)
    (Seq.pair ((Seq.mp.liftTree LTF.UG4.start).mp p)
    (Seq.pair ((Seq.mp.liftTree LTF.UG4.below).mp p)
    (Seq.pair ((Seq.mp.liftTree LTF.UG4.points).mp p)
    (Seq.pair ((Seq.mp.liftTree d).mp h) ((Seq.mp.liftTree LTF.UG4.endpoints).mp p)))))).intro.proof

/-- Introduce the actual cut table and push the whole calculation
through its existential binder. -/
def fromPowers (gen : Rule carrierData (elt g)) :
    Rule powers (ex Diagonal.cuts Stage.criticalData) :=
  cut Cuts.cutRows (Stage.liftEx Diagonal.cuts (critical gen))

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
