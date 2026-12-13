import LTF.C.RankFamily
import LTF.C.PoolMaps
import LTF.C.RestrictedPoints

/-! The G23 interface with the actual nested carrier, table and
interpolation clauses. The formula definitions are synchronized with
U1 at 7bc3d0b. They allow the C package to check its own consequences
independently of the legacy counterexample and the arithmetic tail. -/
namespace LTF.C.Hilbert.C2.Geometry
open LTF Formula
open Descent (edge H R A I)
open Stage (g elt mul)
open Height (D segments)
open CommonRank (piece layer pieceAt query acts law coords)
open OpenB (read)
set_option maxRecDepth 8192

abbrev Rule (p q : Formula) := Tree (imp p q)

def sizeFacts := conj Statement.inductiveAtZero
  (conj (succAt 0 80) (conj (succAt 80 81) (conj (succAt 81 93)
    (read (B.ArithGraph.natural (81 : Fin 100))))))
def ranks := conj (read (B.EmbeddingFormula.limit (82 : Fin 100)))
  (conj (read (B.EmbeddingFormula.limit (83 : Fin 100)))
  (conj (read (B.EmbeddingFormula.aboveOmega (82 : Fin 100)))
  (conj (mem 82 83) (conj (read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84))
    (read (B.EmbeddingFormula.rankStage (83 : Fin 100) 85))))))
def chain := conj (read (B.EmbeddingFormula.mapsTo (87 : Fin 100) 93 82))
  (conj (vacuous 88) (conj (edge 87 88 89)
    (conj (read (B.EmbeddingFormula.firstMoved (86 : Fin 100) 82 89))
      (all 94 (imp (mem 94 81) (read (B.EmbeddingFormula.iterateAt (87 : Fin 100) 86 94)))))))
def last := conj (edge 87 0 95) (conj (edge 87 80 27) (conj (edge 87 81 90)
  (conj (mem 95 27) (conj (mem 27 90) (conj (edge 86 95 27) (edge 86 27 90))))))
def seed := conj sizeFacts (conj ranks
  (conj (read (B.EmbeddingFormula.elementary (86 : Fin 100) 84 85)) (conj chain last)))

def levels := conj (read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  (conj (read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  (conj (mem 30 91) (mem 91 84)))
def limits := conj (read (B.EmbeddingFormula.limit (27 : Fin 100)))
  (conj (read (B.EmbeddingFormula.aboveOmega (27 : Fin 100)))
    (read (B.EmbeddingFormula.limit (90 : Fin 100))))
def identity := IdentityDiagonal.identity
def restricts := conj (read (B.EmbeddingFormula.functionOn (53 : Fin 100) 30))
  (all 94 (imp (mem 94 30) (all 96 (iff (edge 53 94 96) (edge 86 94 96)))))
def inclusion := read (B.EmbeddingFormula.elementary (92 : Fin 100) 30 91)
def elementarity := read (B.EmbeddingFormula.elementary (53 : Fin 100) 30 91)

/-- Every initial segment through gamma containing a moved ordinal
has an edge leaving it. The endpoint is allowed as a cut. -/
def escapes (f : Nat) := all 100 (imp (imp (neg (mem 100 27)) (eq 100 27))
  (imp (ex 101 (conj (mem 101 100) (neg (edge f 101 101))))
    (ex 102 (ex 103 (conj (mem 102 100) (conj (edge f 102 103) (neg (mem 103 100))))))))
def layered := conj seed (conj limits levels)
def restricted := conj layered (conj identity restricts)
def frame := conj restricted (conj inclusion (conj elementarity (escapes 53)))

/-- The pool need not consist of maps with domain exactly D. Some
representatives are lifts whose domain extends strictly beyond D.
Eligibility is tested on their actual restriction and at gamma. -/
def agrees (f j : Nat) := all 104 (imp (mem 104 30)
  (all 105 (iff (edge f 104 105) (edge j 104 105))))
def valid (j t : Fin 120) := conj (read (B.ArithGraph.atMost t 90))
  (conj (read (B.EmbeddingFormula.limit t))
    (conj (read (B.EmbeddingFormula.rankStage t 107))
      (conj (read (B.EmbeddingFormula.elementary j 30 107)) (escapes j.val))))
def eligible (f : Nat) := ex 106 (ex 107 (ex 108
  (conj (valid 108 106) (conj (agrees f 108)
    (conj (edge f 27 106) (all 109 (imp (edge f 27 109) (eq 109 106))))))))
def poolLaw := all 110 (iff (mem 110 Height.pool) (conj (mem 110 84) (eligible 110)))
def traces := ColumnProof.traces
def fibres := HeightFibres.fibres
def generators := conj (conj (Height.clean Descent.I) (Height.describes Height.D Descent.I 92))
  (conj (Height.clean Stage.g) (Height.describes Height.D Stage.g Right.F))
def poolData := conj frame poolLaw
def carrierData := conj poolData (conj traces (conj fibres
  (conj (succAt 90 Descent.A) generators)))

def products := conj carrierData law
def onCarrier := RankQuery.onCarrier
def deterministic := ProductTotal.deterministic (acts 110 111 112) (acts 110 111 113)
def ready := conj products (conj onCarrier deterministic)
def ticket := conj ready (ex 115 RankColumns.selected)
def selected := conj ticket (conj (Stage.column g) (coords g))

def representative := HeightFibres.representative
def lifted := HeightFibres.lifted
def samePiece := ex 115 (ex 116 (ex 117 (ex 118
  (conj (elt 115) (conj (coords 115)
    (conj (layer 116 117) (conj (piece 115 117 118)
      (conj (edge Height.F 116 Height.i) (edge Height.F 118 Height.B)))))))))
def interpolationBody := conj ticket (conj Height.source
  (conj representative (conj Height.ordinalData (conj lifted samePiece))))
def request := all 1 (all 3 (imp Height.source (Height.block Height.names interpolationBody)))


def rank : Rule carrierData IdentityDiagonal.rankData := by
  have c : Seq [carrierData] carrierData := Seq.top
  have l : Seq [carrierData] layered := c.first.first.first.first
  exact (Seq.pair l.second.first.first l.second.second.first).intro.proof

def fromTicket : Rule ticket RankStages.ticket := by
  have t : Seq [ticket] ticket := Seq.top
  have c := t.first.first.first
  have r := (Seq.mp.liftTree rank).mp c
  exact (Seq.pair r (Seq.pair c.second.first (Seq.pair t.first.first.second t.second))).intro.proof

/-- G22 and the corrected G23 use only the clean input, exactly as
specified by the height graph. -/
def recognize : Rule ticket Height.recognize := by
  have t : Seq [ticket] RankStages.ticket := ⟨fromTicket⟩
  exact ((Seq.mp.liftTree RankStages.recognize).mp t).intro.proof

def record : Rule ticket Height.record := by
  have t : Seq [ticket] ticket := Seq.top
  have f : Seq [ticket] fibres := t.first.first.first.second.second.first
  exact ((Seq.mp.liftTree HeightFibres.record).mp f).intro.proof

def total : Rule ready Stage.total := by
  have h : Seq [ready] ready := Seq.top
  exact (((Seq.mp.liftTree RankQuery.total).mp h.first.second).mp h.second.first).intro.proof

def single : Rule products deterministic :=
  (Seq.mp.liftTree (Δ:=[products]) (ProductTotal.single (query 110 111))).intro.proof

def diagonalFree : Rule carrierData Right.diagonalFree := by
  have h : Seq [carrierData] carrierData := Seq.top
  have i : Seq [carrierData] identity := h.first.first.first.second.first
  have a := (Seq.mp.liftTree rank).mp h
  have b := h.second.second.second.second.first.second
  exact ((((Seq.mp.liftTree IdentityDiagonal.derive).mp a).mp i).mp b).intro.proof

private def rightPart : Formula → Formula
  | .neg (.imp _ (.neg b)) => b
  | p => p

private def allValues : Rule poolLaw HeightFibres.total :=
  PoolMaps.total (read (B.EmbeddingFormula.limit (106 : Fin 120)))
    (read (B.EmbeddingFormula.rankStage (106 : Fin 120) 107))
    (rightPart (read (B.EmbeddingFormula.mapsTo (108 : Fin 120) 30 107)))
    (rightPart (read (B.EmbeddingFormula.elementary (108 : Fin 120) 30 107)))
    (escapes 108) (all 109 (imp (edge 110 27 109) (eq 109 106)))

def cover : Rule carrierData Stage.covered := by
  have c : Seq [carrierData] carrierData := Seq.top
  have s := c.second.second.second.first
  have b := ((Seq.mp.liftTree (HeightCover.valueBound (rightPart (valid 108 106))
    (agrees 110 108) (all 109 (imp (edge 110 27 109) (eq 109 106))))).mp c.first.second).mp s
  exact ((((Seq.mp.liftTree HeightCover.cover).mp c.second.second.first).mp c.second.first).mp b).intro.proof

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def inColumn : Rule RankStages.ticket HeightFibres.cuts := by
  have h : Seq [RankStages.ticket] RankStages.ticket := Seq.top
  have r := (Seq.mp.liftTree RankFamily.cuts).mp h.first
  have d : Seq [RankStages.ticket] HeightFibres.cuts := by
    apply Seq.obtainEx h.second.second.second _ (fresh (by decide +kernel)) (by decide)
    have a : Seq [RankColumns.selected,RankStages.ticket] RankColumns.selected := Seq.top
    exact r.weak.mp a.second.second
  exact d.intro.proof

/-- Both edges and the F-image use a single cut. The cut is available
even when the output cell is negative. -/
def fill : Rule interpolationBody Height.filled := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have l : Seq [interpolationBody] poolLaw := h.first.first.first.first.first.second
  have c := (Seq.mp.liftTree inColumn).mp ((Seq.mp.liftTree fromTicket).mp h.first)
  have v := (Seq.mp.liftTree allValues).mp l
  exact ((((Seq.mp.liftTree HeightFibres.fill).mp c).mp v).mp h.second.second.first.first).intro.proof

private def under {p q : Formula} (a : Formula) (d : Rule p q) :
    Rule (imp a p) (imp a q) := by
  have h : Seq [a,imp a p] (imp a p) := Seq.top.weak
  exact ((Seq.mp.liftTree d).mp (h.mp Seq.top)).intro.intro.proof

private def liftBlock {p q : Formula} (d : Rule p q) :
    (vs : List Nat) → Rule (Height.block vs p) (Height.block vs q)
  | [] => d
  | i::is => Stage.liftEx i (liftBlock d is)

def atSource (agree : Rule interpolationBody Height.compatible) :
    Rule interpolationBody Height.data := by
  have h : Seq [interpolationBody] interpolationBody := Seq.top
  have f : Seq [interpolationBody] fibres := h.first.first.first.first.second.second.first
  have g := ((Seq.mp.liftTree HeightFibres.sourceClean).mp f).mp h.second.first
  have m := h.second.second
  have k := m.second.second.first
  have l := (Seq.mp.liftTree fill).mp h
  have u := (Seq.mp.liftTree agree).mp h
  have t : Seq [interpolationBody] Height.traceData :=
    Seq.pair (Seq.pair g m.first) (Seq.pair k.first
      (Seq.pair k.second.first (Seq.pair k.second.second (Seq.pair l u))))
  exact (Seq.pair m.second.first t).intro.proof

def localStep (interpolate : Rule ticket request)
    (agree : Rule interpolationBody Height.compatible) : Rule ticket Stage.localData := by
  have h : Seq [ticket] request := ⟨interpolate⟩
  have d := DirectRules.underAll 1 (DirectRules.underAll 3
    (under Height.source (liftBlock (atSource agree) Height.names)))
  have r : Seq [ticket] Height.record := ⟨record⟩
  have u : Seq [ticket] Height.recognize := ⟨recognize⟩
  exact (Seq.pair (Seq.pair r u) ((Seq.mp.liftTree d).mp h)).intro.proof

#check recognize
#print axioms recognize
#print axioms record
#print axioms total
#print axioms single
#print axioms cover
#print axioms diagonalFree
#print axioms fill
#check localStep
#print axioms localStep
end LTF.C.Hilbert.C2.Geometry
