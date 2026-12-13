import LTF.U1.Rules
import LTF.C.AppliedCut
import LTF.C.RankCut
import LTF.C.Witness

/-! One source context and a disjoint set of names for the rank data.
The arithmetic predecessor names will be rebound under Statement.backwards. -/
namespace LTF.U1.Geometry
open LTF.C LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Descent (edge)
open OpenB (read)

def extra := conj RankCut.result WitnessTransfer.allLengths
def base := AppliedCut.conclusion :: ChainTail.result :: OpenB.context

def recovered : Seq OpenB.context extra := by
  have j : Seq OpenB.context OpenB.elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have v : Seq OpenB.context OpenB.domainStage :=
    Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have l : Seq OpenB.context OpenB.low :=
    Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  exact Seq.pair ((Seq.mp.liftTree RankCut.derive).mp (Seq.pair l v))
    ((Seq.mp.liftTree WitnessTransfer.derive).mp j)

/-- Evaluation of the original chain using fresh names. The length m
has successor 93. The full chain 87 is distinct from the prefix U. -/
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
def names := [80,81,82,83,84,85,86,87,88,89,90,93,95,27]
def copyGoal := Statement.backwards (Height.block names seed)
abbrev Copy := Seq (extra :: base) copyGoal

def close (a : Copy) (r : Rule (Height.block names seed) LocalProduct.input) :
    Checked Direct.segmentInput := by
  have u : Seq base copyGoal := a.intro.mp recovered.weak.weak
  have v : Seq base Direct.segmentGoal := (Seq.mp.liftTree (underBackwards r)).mp u
  exact AppliedCut.finish v

/-- The two rank levels and the actual restricted graph. -/
def levels := conj (read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  (conj (read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91))
  (conj (mem 30 91) (mem 91 84)))
def limits := conj (read (B.EmbeddingFormula.limit (27 : Fin 100)))
  (conj (read (B.EmbeddingFormula.aboveOmega (27 : Fin 100)))
    (read (B.EmbeddingFormula.limit (90 : Fin 100))))
def identity := conj (read (B.EmbeddingFormula.functionOn (92 : Fin 100) 30))
  (all 94 (imp (mem 94 30) (edge 92 94 94)))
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
def traces := all 110 (iff (Stage.elt 110) (conj (Height.clean 110)
  (ex 111 (conj (mem 111 Height.pool) (Height.describes Height.D 110 111)))))
def fibres := all 110 (all 112 (iff (edge Descent.H 110 112)
  (conj (Height.clean 110) (ex 111 (conj (mem 111 Height.pool)
    (conj (Height.describes Height.D 110 111) (edge 111 27 112)))))))
def generators := conj (conj (Height.clean Descent.I) (Height.describes Height.D Descent.I 92))
  (conj (Height.clean Stage.g) (Height.describes Height.D Stage.g Right.F))
def poolData := conj frame poolLaw
def carrierData := conj poolData (conj traces (conj fibres
  (conj (succAt 90 Descent.A) generators)))

end LTF.U1.Geometry
