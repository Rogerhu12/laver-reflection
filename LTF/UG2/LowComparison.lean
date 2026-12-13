import LTF.UG2.LowSites

/- G14. Adapted from integration/UG3 at 50af195, LTF/UG3/Need.lean. -/
/-! Two remaining comparisons are kept separate. The first identifies
the image level. The second is the truth agreement at every internal
arity, for the very graph obtained by restriction. -/
namespace LTF.UG2.LowProof
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1 LTF.U1.Geometry
open Height (D)
open RankRule (sub)
open Descent (edge)
open Coordinate (total)
open Relation (fresh)
open OpenB (read)
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
open Small (agreesAt truthOn)

def sourceCut := conj (mem 64 27) (conj (Small.level 64 68)
  (conj (edge 108 64 70) (edge 108 68 73)))
def rankImages := all 64 (all 68 (all 70 (all 73 (imp sourceCut (Small.level 70 73)))))

def comparisonBody := conj (read (B.EmbeddingFormula.language (120 : Fin 124) 121))
  (conj (read (B.EmbeddingFormula.tarski (120 : Fin 124) 68 121 122))
    (conj (read (B.EmbeddingFormula.tarski (120 : Fin 124) 73 121 123))
      (read (B.EmbeddingFormula.agreement (74 : Fin 124) 120 68 73 121 122 123))))

def comparisonClause := all 120 (imp (read (B.ArithGraph.natural (120 : Fin 121)))
  (ex 121 (ex 122 (ex 123 comparisonBody))))
def restrictionTruth := all 64 (all 68 (all 70 (all 73 (all 74 (imp sourceCut
  (imp (Small.level 70 73) (imp (truthOn 68)
    (imp (restriction 108 68 73 74) comparisonClause))))))))

private def localEmbedding := read (B.EmbeddingFormula.elementary (74 : Fin 120) 68 73)
private def assemble : Rule (restriction 108 68 73 74) (imp comparisonClause localEmbedding) := by
  let p := restriction 108 68 73 74
  have h : Seq [p] p := Seq.top
  let m := read (B.EmbeddingFormula.mapsTo (74 : Fin 120) 68 73)
  have a : Seq [p] m := (Seq.mp.liftTree
    (Alpha.sound 72 (AtomicClause.maps 74 68 73) m (by decide +kernel))).mp h.second
  have u : Seq [comparisonClause,p] localEmbedding := Seq.pair a.weak Seq.top
  exact u.intro.intro.proof

private def certificateAt (b : Fin 120) :=
  conj (read (B.EmbeddingFormula.limit b))
    (conj (read (B.EmbeddingFormula.rankStage b 73))
      (conj localEmbedding (agreesAt 68 119 74)))

private def passage := conj sites (conj (Small.level 64 68)
  (conj (truthOn 68) (conj (agreesAt 117 108 119) (edge 108 64 70))))
private def comparisonsAt := conj rankImages restrictionTruth
private def finish : Rule comparisonsAt (imp passage (imp (edge 108 68 73)
    (imp (restriction 108 68 73 74) (certificateAt 70)))) := by
  let Γ := [restriction 108 68 73 74,edge 108 68 73,passage,comparisonsAt]
  have h : Seq Γ comparisonsAt := Seq.top.weak.weak.weak
  have p : Seq Γ passage := Seq.top.weak.weak
  have f : Seq Γ (restriction 108 68 73 74) := Seq.top
  have t : Seq Γ sourceCut := Seq.pair p.first.first (Seq.pair p.second.first
    (Seq.pair p.second.second.second.second Seq.top.weak))
  have l := h.first.spec.spec.spec.spec.mp t
  have q := (((h.second.spec.spec.spec.spec.spec.mp t).mp l).mp p.second.second.first).mp f
  have m := ((Seq.mp.liftTree assemble).mp f).mp q
  have e := (((Seq.mp.liftTree meet).mp p.first).mp p.second.second.second.first).mp f.first
  let a := conj (read (B.EmbeddingFormula.limit (70 : Fin 120)))
    (read (B.EmbeddingFormula.rankStage (70 : Fin 120) 73))
  have k : Seq Γ a := (Seq.mp.liftTree (Alpha.sound 96 (Small.level 70 73) a
    (by decide))).mp l
  exact (Seq.pair k.first (Seq.pair k.second (Seq.pair m e))).intro.intro.intro.intro.proof

private def functions := conj (total 108 D) (CriticalMove.members.change 5 108)
private def restrictHere : Rule functions (imp sites (imp (edge 108 68 73)
    (ex 74 (restriction 108 68 73 74)))) := by
  let Γ := [edge 108 68 73,sites,functions]
  have s : Seq Γ sites := Seq.top.weak
  have t : Seq Γ (imp functions (imp (sub 68 D) (imp (edge 108 68 73)
      (ex 53 (restriction 108 68 73 53))))) :=
    (((Seq.mp.liftTree trim).inst 108 (by decide)).inst 68 (by decide)).inst 73 (by decide)
  have a := ((t.mp Seq.top.weak.weak).mp s.second.second.second.second.second).mp Seq.top
  have u : Seq Γ (ex 74 (restriction 108 68 73 74)) :=
    (Seq.mp.liftTree (Alpha.sound 72 (ex 53 (restriction 108 68 73 53))
      (ex 74 (restriction 108 68 73 74)) (by decide +kernel))).mp a
  exact u.intro.intro.intro.proof

private def produce : Rule functions (imp comparisonsAt (imp passage
    (ex 73 (ex 74 (certificateAt 70))))) := by
  let Γ := [passage,comparisonsAt,functions]
  have h : Seq Γ functions := Seq.top.weak.weak
  have p : Seq Γ passage := Seq.top
  have a := ((Seq.mp.liftTree nextLevel).mp h.first).mp p.first
  have r := ((Seq.mp.liftTree restrictHere).mp h).mp p.first
  have b := ((Seq.mp.liftTree finish).mp Seq.top.weak).mp p
  have u : Seq Γ (ex 73 (ex 74 (certificateAt 70))) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (r.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 73 (Seq.witness 74 ((b.weak.weak.mp Seq.top.weak).mp Seq.top))
  exact u.intro.intro.intro.proof

private def localResult := all 119 (imp (agreesAt 117 108 119)
  (all 64 (all 68 (imp (mem 64 116) (imp (Small.level 64 68) (imp (truthOn 68)
    (all 70 (imp (edge 119 64 70) (conj unique (ex 73 (ex 74 (certificateAt 70))))))))))))

private def derive : Rule layered (imp (valid 108 106)
    (imp condition (imp comparisonsAt localResult))) := by
  let Γ := [edge 119 64 70,truthOn 68,Small.level 64 68,mem 64 116,
    agreesAt 117 108 119,comparisonsAt,condition,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have c : Seq Γ condition := Seq.top.weak.weak.weak.weak.weak.weak
  have m : Seq Γ comparisonsAt := Seq.top.weak.weak.weak.weak.weak
  have a : Seq Γ (agreesAt 117 108 119) := Seq.top.weak.weak.weak.weak
  have b : Seq Γ containedCut := Seq.pair Seq.top.weak.weak.weak Seq.top.weak.weak
  have p := (((Seq.mp.liftTree positions).mp h).mp c).mp b
  have f := (Seq.mp.liftTree comparisonFacts).mp v
  have r := ((((Seq.mp.liftTree selectedEntry).mp f.first).mp p).mp a).mp Seq.top
  have u : Seq Γ passage := Seq.pair p (Seq.pair b.second
    (Seq.pair Seq.top.weak (Seq.pair a r.first)))
  have t := (((Seq.mp.liftTree produce).mp f).mp m).mp u
  have w := Seq.gen 70 (Seq.pair r.second t).intro (fresh (by decide +kernel))
  have y := Seq.gen 68 w.intro.intro.intro (fresh (by decide +kernel))
  have z := Seq.gen 64 y (fresh (by decide +kernel))
  exact (Seq.gen 119 z.intro (fresh (by decide +kernel))).intro.intro.intro.intro.proof

private def renameLocal : Rule localResult need :=
  Alpha.sound 8 localResult need (by decide +kernel)

def fromRestrictions : Rule layered (imp (valid 108 106) (imp condition
    (imp rankImages (imp restrictionTruth need)))) := by
  let Γ := [restrictionTruth,rankImages,condition,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak.weak.weak
  have a := (((Seq.mp.liftTree derive).mp h).mp v).mp Seq.top.weak.weak
  have u := a.mp (Seq.pair Seq.top.weak Seq.top)
  exact ((Seq.mp.liftTree renameLocal).mp u).intro.intro.intro.intro.intro.proof

end LTF.UG2.LowProof
