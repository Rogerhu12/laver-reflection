import LTF.C.HeightFibres
import LTF.U1.Boundary
import LTF.U1.Guard

namespace LTF.U1.Geometry
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge I R H A X)
open Stage (g elt mul)
open Height (D segments)

/-- A cut of y on the square of a rank level below gamma.
All tests on the resulting graph use the same set S. -/
def piece (y v s : Nat) := conj (Height.clean s)
  (Height.tests D (iff (Height.cell s)
    (conj (Height.inSquare v) (Height.cell y))))
def layer (a v : Fin 140) := conj (mem a.val 27)
  (OpenB.read (B.EmbeddingFormula.rankStage a v))
def pieceAt (y : Nat) (v : Fin 140) (s : Nat) := ex 128 (conj (layer 128 v) (piece y v.val s))
def query (x y : Nat) := ex 121 (ex 122 (ex 123
  (conj (pieceAt y 121 122) (conj (Height.inSquare 121)
    (conj (Lift.ordered 123 15 16) (edge x 122 123))))))
def acts (x y z : Nat) := conj (Height.clean z)
  (Height.tests D (iff (Height.cell z) (query x y)))
def law := all 110 (all 111 (imp (conj (elt 110) (elt 111))
  (all 112 (iff (mul 110 111 112) (acts 110 111 112)))))
def products := conj carrierData law
def onCarrier := all 110 (all 111 (imp (conj (elt 110) (elt 111))
  (ex 112 (conj (elt 112) (acts 110 111 112)))))
def deterministic := all 110 (all 111 (imp (conj (elt 110) (elt 111))
  (all 112 (all 113 (imp (acts 110 111 112) (imp (acts 110 111 113) (eq 112 113)))))))
def ready := conj products (conj onCarrier deterministic)
def coords (y : Nat) := all 124 (all 125 (iff (edge segments 124 125)
  (ex 126 (conj (pieceAt y 126 125) (mem 124 126)))))
def ticket := conj ready (ex 115 (conj (elt 115)
  (conj (Stage.column 115) (coords 115))))
def selected := conj ticket (conj (Stage.column g) (coords g))

/-- Split interpolation before existential closure. These are the
shared image coordinates, not separately chosen interpolants. -/
def representative := conj (mem Height.F Height.pool) (Height.describes D 3 Height.F)
def lifted := conj (mem Height.K Height.pool)
  (conj (all 15 (imp (mem 15 D) (mem 15 Height.V)))
    (Height.describes Height.V Height.B Height.K))
def samePiece := ex 115 (ex 116 (ex 117 (ex 118
  (conj (elt 115) (conj (coords 115)
    (conj (layer 116 117) (conj (piece 115 117 118)
      (conj (edge Height.F 116 Height.i) (edge Height.F 118 Height.B)))))))))
def interpolationBody := conj ticket (conj Height.source
  (conj representative (conj Height.ordinalData (conj lifted samePiece))))
def request := all 1 (all 3 (imp Height.source (Height.block Height.names interpolationBody)))

def fullRow := all 110 (all 111 (iff (edge Right.L 110 111)
  (conj (elt 110) (mul g 110 111))))
def initialQ := all 4 (imp (vacuous 4) (conj (edge Orbit.Q 4 g)
  (all 15 (imp (edge Orbit.Q 4 15) (eq 15 g)))))
def leftGraphs := conj selected (conj fullRow (conj initialQ
  (conj Orbit.indices (conj Orbit.values Orbit.recurrence))))
def prefixU := all 110 (all 111 (iff (edge Right.U 110 111)
  (conj (mem 110 80) (edge 87 110 111))))
def prefixP := conj (all 4 (imp (vacuous 4)
  (conj (edge Right.P 4 g) (all 15 (imp (edge Right.P 4 15) (eq 15 g))))))
  (conj Right.powers (ex 15 (edge Right.P 0 15)))
def powers := conj leftGraphs (conj prefixU prefixP)
def rows := all 110 (imp (elt 110) (ex 111 (conj (edge Diagonal.cuts 110 111)
  (all 112 (imp (edge Diagonal.cuts 110 112) (eq 111 112))))))
def cutsLaw := all 110 (all 111 (imp (edge Diagonal.cuts 110 111)
  (conj (elt 110) (all 112 (all 113 (iff (edge 111 112 113) (pieceAt 110 112 113)))))))
def system := conj powers (conj rows cutsLaw)

structure Inputs where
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

private def liftBlock {p q : Formula} (d : Rule p q) :
    (vs : List Nat) → Rule (Height.block vs p) (Height.block vs q)
  | [] => d
  | i::is => Stage.liftEx i (liftBlock d is)

def interpolate (a : Inputs) : Rule ticket Height.interpolation := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have m := h.second.second
  have k := m.second.second.first
  have l := (Seq.mp.liftTree a.fill).mp h
  have u := (Seq.mp.liftTree a.agree).mp h
  -- These fibres and the edge in Height.source belong to the same ticket.
  have f : Seq [interpolationBody] fibres := h.first.first.first.first.second.second.first
  have g := ((Seq.mp.liftTree HeightFibres.sourceClean).mp f).mp h.second.first
  have t : Seq [interpolationBody] Height.traceData :=
    Seq.pair (Seq.pair g m.first) (Seq.pair k.first
      (Seq.pair k.second.first (Seq.pair k.second.second (Seq.pair l u))))
  have d : Rule interpolationBody Height.data := (Seq.pair m.second.first t).intro.proof
  exact cut a.interpolate (underAll 1 (underAll 3
    (underImp Height.source (liftBlock d Height.names))))

def localStep (a : Inputs) : Rule ticket Stage.localData :=
  both (both a.record a.cleanStep) (interpolate a)

def familyStep (a : Inputs) : Rule ready (Stage.allColumns Stage.localData) :=
  cut a.family (underAll 41 (underImp (elt 41) (Stage.liftEx R (Stage.liftEx segments
    (both project (cut (p := conj (Stage.column 41) ticket)
      (q := ticket) (Seq.top (Γ := []) (p := conj (Stage.column 41) ticket)).second.intro.proof
      (localStep a)))))))

def graphStep (a : Inputs) : Rule ready LocalProduct.graphs := by
  have h : Seq [ready] ready := Seq.top
  have c := h.first.first
  have ends := Seq.pair ((Seq.mp.liftTree a.unit).mp c) ((Seq.mp.liftTree a.generator).mp c)
  have m := (Seq.mp.liftTree a.total).mp h
  have u := (Seq.mp.liftTree a.units).mp h
  have r := (Seq.mp.liftTree a.readings).mp h
  have b := (Seq.mp.liftTree a.cover).mp c
  exact (Seq.pair ends (Seq.pair m (Seq.pair u (Seq.pair r b)))).intro.proof

def orbitStep (a : Inputs) : Rule powers
    (conj Stage.links (conj Stage.leftData Right.powers)) := by
  have h : Seq [powers] powers := Seq.top
  have l := h.first
  have z := l.second.second.first
  have p := h.second.second
  have o : Seq [powers] Stage.origin := by
    have f : Rule (conj initialQ prefixP) Stage.origin := by
      have d : Seq [conj initialQ prefixP] (conj initialQ prefixP) := Seq.top
      have q := d.first.spec.weak.mp (Seq.top : Seq [vacuous 4,conj initialQ prefixP] (vacuous 4))
      have t := d.second.first.spec.weak.mp (Seq.top : Seq [vacuous 4,conj initialQ prefixP] (vacuous 4))
      have n := Seq.pair q.first (Seq.pair q.second t.second)
      exact (Seq.gen 4 n.intro (by
        intro w hw
        obtain rfl := List.mem_singleton.mp hw
        decide)).intro.proof
    exact (Seq.mp.liftTree f).mp (Seq.pair z p)
  have link : Seq [powers] Stage.links := Seq.pair l.first.second.first
    (Seq.pair ((Seq.mp.liftTree a.row).mp l) o)
  have b := l.second.second.second
  have graph : Seq [powers] Orbit.graphLaws := Seq.pair b.first
    (Seq.pair ((Seq.mp.liftTree a.bounded).mp l) (Seq.pair b.second.first
      (Seq.pair b.second.second ((Seq.mp.liftTree a.realized).mp l))))
  exact (Seq.pair link (Seq.pair (Seq.pair ((Seq.mp.liftTree a.boundTrans).mp l) graph)
    p.second.first)).intro.proof

def criticalStep (a : Inputs) : Rule system Stage.criticalData := by
  have h : Seq [system] system := Seq.top
  have p := h.first
  have c : Seq [system] carrierData := p.first.first.first.first.first.first
  have d : Rule system Diagonal.localLaws := both a.action
    (both a.restrictDiagonal (both a.common a.transport))
  exact (Seq.pair ((Seq.mp.liftTree a.diagonalFree).mp c)
    (Seq.pair ((Seq.mp.liftTree a.start).mp p)
    (Seq.pair ((Seq.mp.liftTree a.below).mp p)
    (Seq.pair ((Seq.mp.liftTree a.points).mp p)
    (Seq.pair ((Seq.mp.liftTree d).mp h) ((Seq.mp.liftTree a.endpoints).mp p)))))).intro.proof

def setup (a : Inputs) : Rule system LocalProduct.setup := by
  have h : Seq [system] system := Seq.top
  have t : Seq [system] ticket := h.first.first.first.first
  have r := t.first
  have n : Seq [system] Statement.inductiveAtZero :=
    r.first.first.first.first.first.first.first.first.first
  have m := Seq.pair ((Seq.mp.liftTree (graphStep a)).mp r)
    ((Seq.mp.liftTree (orbitStep a)).mp h.first)
  have l := (Seq.mp.liftTree (localStep a)).mp t
  have u := (Seq.mp.liftTree (familyStep a)).mp r
  exact (Seq.pair n (Seq.pair m (Seq.pair l
    (Seq.pair u ((Seq.mp.liftTree (criticalStep a)).mp h))))).intro.proof

private def bindStep {p q : Formula} (vs : List Nat) (hv : 0 ∉ vs)
    (d : Rule p (Height.block vs q)) (e : Rule q LocalProduct.input) :
    Rule p LocalProduct.input :=
  cut d (forgetBlock LocalProduct.free e vs hv)

def build (a : Inputs) : Rule seed LocalProduct.input := by
  have endStep : Rule system LocalProduct.input :=
    cut (setup a) (introduceBind LocalProduct.setup 76)
  have k := bindStep [Diagonal.cuts] (by decide) a.cutRows endStep
  have j := bindStep [Right.U,Right.P] (by decide) a.right k
  have i := bindStep [Right.L,Orbit.Q,X] (by decide) a.left j
  have h := bindStep [R,segments] (by decide) a.chooseG i
  have m : Rule products ready := keep (both a.closure a.single)
  have f := bindStep [Stage.table] (by decide) a.table (cut m h)
  have e := bindStep [Stage.carrier,H,A,I,g] (by decide) a.carrier f
  have d := bindStep [Height.pool] (by decide) a.pool e
  have l : Rule restricted frame :=
    keep (both a.includeLevels (both a.restrictMap a.exitCut))
  have b := bindStep [92,53] (by decide) a.maps (cut l d)
  exact cut (keep a.limit) (bindStep [30,91] (by decide) a.levelsAt b)

def segment (a : Inputs) : Checked Direct.segmentInput :=
  close a.copy (forgetBlock LocalProduct.free (build a) names (by decide))

end LTF.U1.Geometry
