import LTF.C.RankRange
import LTF.C.RankQuery
import LTF.C.Columns

/-! Specialize the repair to the rank-indexed table and coordinate
formulas. Only the first two projections of the represented column
mention the actual table. No unguarded extension is manufactured. -/
namespace LTF.C.Hilbert.RankColumns
open Formula
open IdentityDiagonal (rankData)
open CommonRank (chain below law coords)
open Height (D segments)
open Stage (elt column)

set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def ranks := conj rankData (conj below chain)
def selected := conj (elt 115) (conj (column 115) (coords 115))
def ticket := conj ranks (conj ColumnProof.traces (conj law (ex 115 selected)))

def translate : Tree (imp ranks (imp law (imp (coords 115)
    (conj (ColumnProof.law 115) SegmentQuery.rangeLaw)))) := by
  let Γ := [coords 115,law,ranks]
  have c : Seq Γ (coords 115) := Seq.top
  have h : Seq Γ ranks := Seq.top.weak.weak
  have p := (((Seq.mp.liftTree RankQuery.columnLaw).mp Seq.top.weak).mp c).mp h.second.second
  have r := (((Seq.mp.liftTree RankRange.rangeLaw).mp h.first).mp h.second.first).mp c
  exact (Seq.pair p r).intro.intro.intro.proof

/-- Positive recognition on the original rank-indexed column. -/
def recognize : Tree (imp ticket Height.recognize) := by
  have h : Seq [ticket] ticket := Seq.top
  have c := (Seq.mp.liftTree IdentityDiagonal.cells).mp h.first.first
  have l := ((Seq.mp.liftTree translate).mp h.first).mp h.second.second.first
  have d : Seq [ticket] Height.recognize := by
    apply Seq.obtainEx h.second.second.second _ (fresh (by decide +kernel)) (by decide)
    have a : Seq [selected,ticket] selected := Seq.top
    have t := l.weak.mp a.second.second
    have b := ((Seq.mp.liftTree SegmentQuery.fromCells).mp c.weak).mp t.second
    have k : Seq [selected,ticket] ColumnProof.fixed :=
      Seq.pair a.first (Seq.pair a.second.first t.first)
    exact (((Seq.mp.liftTree ColumnProof.step).mp h.second.first.weak).mp b).mp k
  exact d.intro.proof

def checkedRecognition : Checked (closed (imp ticket Height.recognize)) :=
  compile (Tree.bindAll recognize)

def commonCuts := Height.tests D (ex 17 HeightFibres.common)
def data := conj (coords 115) (conj commonCuts HeightFibres.request)
def family := all 115 (imp (elt 115) (ex segments data))

def cutBounds : Tree (imp SegmentQuery.rangeLaw (imp commonCuts HeightFibres.cuts)) := by
  let Γ := [Height.inSquare D,commonCuts,SegmentQuery.rangeLaw]
  have h : Seq Γ commonCuts := Seq.top.weak
  have r : Seq Γ SegmentQuery.rangeLaw := Seq.top.weak.weak
  have d : Seq Γ (ex 17 (conj HeightFibres.common (mem 17 D))) := by
    apply Seq.obtainEx (h.spec.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 17 (Seq.pair Seq.top (r.spec.spec.weak.mp Seq.top.first))
  have a := Seq.gen 16 d.intro (fresh (by decide))
  exact (Seq.gen 15 a (fresh (by decide))).intro.intro.proof

private def convertPiece : Tree (imp ranks (imp law (imp data (Columns.pieces 115)))) := by
  let Γ := [data,law,ranks]
  have h : Seq Γ data := Seq.top
  have l : Seq Γ law := Seq.top.weak
  have a := (((Seq.mp.liftTree translate).mp Seq.top.weak.weak).mp l).mp h.first
  have d := ((Seq.mp.liftTree cutBounds).mp a.second).mp h.second.first
  exact (Seq.pair a.first (Seq.pair a.second (Seq.pair d h.second.second))).intro.intro.intro.proof

def convertFamily : Tree (imp ranks (imp law (imp family Columns.family))) := by
  let Γ := [elt 115,family,law,ranks]
  have f : Seq Γ family := Seq.top.weak
  have l : Seq Γ law := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree convertPiece).mp Seq.top.weak.weak.weak).mp l
  have d : Seq Γ (ex segments (Columns.pieces 115)) := by
    apply Seq.obtainEx (f.spec.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness segments (a.weak.mp Seq.top)
  exact (Seq.gen 115 d.intro (fresh (by decide +kernel))).intro.intro.intro.proof

def allColumns : Tree (imp ranks (imp law (imp RankQuery.onCarrier (imp Columns.shared
    (imp family (Stage.allColumns Stage.localData)))))) := by
  let Γ := [family,Columns.shared,RankQuery.onCarrier,law,ranks]
  have l : Seq Γ law := Seq.top.weak.weak.weak
  have f : Seq Γ family := Seq.top
  have d := (((Seq.mp.liftTree convertFamily).mp Seq.top.weak.weak.weak.weak).mp l).mp f
  have t := ((Seq.mp.liftTree RankQuery.total).mp l).mp Seq.top.weak.weak
  exact ((((Seq.mp.liftTree Columns.build).mp t).mp Seq.top.weak).mp d).intro.intro.intro.intro.intro.proof

#check checkedRecognition
#print axioms checkedRecognition
#check allColumns
#print axioms allColumns
end LTF.C.Hilbert.RankColumns
