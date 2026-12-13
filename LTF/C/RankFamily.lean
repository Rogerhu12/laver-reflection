import LTF.C.RankSquare
import LTF.C.RankCutSet
import LTF.C.CoordinateSet
import LTF.C.ColumnInput

/-! The lower rank, trace and coordinate graph are now constructed in
ZF. The only local premise left here is a lift with the required
agreements for every right factor and its coordinate relation. -/
namespace LTF.C.Hilbert.RankFamily
open Formula
open CommonRank (pieceAt level together coords law)
open Height (D segments inSquare)
open Stage (elt)
open IdentityDiagonal (rankData)
open RankColumns (commonCuts family)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def coordinate : Tree (imp rankData (ex segments (coords 115))) := by
  have h : Seq [rankData] rankData := Seq.top
  have r := (Seq.mp.liftTree RankStages.derive).mp h
  exact (((Seq.mp.liftTree CoordinateSet.build).mp h).mp r.second.first).intro.proof

def common : Tree (imp rankData (imp (coords 115) commonCuts)) := by
  let Γ := [inSquare D,coords 115,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have c : Seq Γ (coords 115) := Seq.top.weak
  have k := (Seq.mp.liftTree RankStages.derive).mp h
  have z := (((Seq.mp.liftTree CommonRank.derive).mp c).mp k.second.second).second
  have w := ((Seq.mp.liftTree RankSquare.common).mp h).mp Seq.top
  have r : Seq Γ (ex 17 HeightFibres.common) := by
    apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide)
    let p := conj (level 126) (inSquare 126)
    have u : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree RankCutSet.atLevel).mp u.first) _
      (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 17 (z.weak.weak.mp (Seq.witness 126 (Seq.pair Seq.top u.second.weak)))
  have a := Seq.gen 16 r.intro (fresh (by decide +kernel))
  exact (Seq.gen 15 a (fresh (by decide +kernel))).intro.intro.proof

def cuts : Tree (imp rankData (imp (coords 115) HeightFibres.cuts)) := by
  let Γ := [coords 115,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have c : Seq Γ (coords 115) := Seq.top
  have r := (Seq.mp.liftTree RankStages.derive).mp h
  have m := ((Seq.mp.liftTree common).mp h).mp c
  have j := (((Seq.mp.liftTree RankRange.rangeLaw).mp h).mp r.second.first).mp c
  exact (((Seq.mp.liftTree RankColumns.cutBounds).mp j).mp m).intro.intro.proof

def fill : Tree (imp rankData (imp (coords 115) (imp HeightFibres.total
    (imp (mem Height.F Height.pool) Height.filled)))) := by
  have h : Seq [coords 115,rankData] rankData := Seq.top.weak
  have d := ((Seq.mp.liftTree cuts).mp h).mp Seq.top
  exact ((Seq.mp.liftTree HeightFibres.fill).mp d).intro.intro.proof

def lifts := all 115 (imp (elt 115) (all segments (imp (coords 115) HeightFibres.request)))

def construct : Tree (imp rankData (imp lifts family)) := by
  let Γ := [elt 115,lifts,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have l : Seq Γ lifts := Seq.top.weak
  have d := (l.spec.mp Seq.top).spec
  have u : Seq Γ (ex segments RankColumns.data) := by
    apply Seq.obtainEx ((Seq.mp.liftTree coordinate).mp h) _ (fresh (by decide +kernel)) (by decide)
    have c : Seq (coords 115::Γ) (coords 115) := Seq.top
    have m := ((Seq.mp.liftTree common).mp h.weak).mp c
    exact Seq.witness segments (Seq.pair c (Seq.pair m (d.weak.mp c)))
  exact (Seq.gen 115 u.intro (fresh (by decide +kernel))).intro.intro.proof

def pieces : Tree (imp rankData (imp law (imp lifts Columns.family))) := by
  let Γ := [lifts,law,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have r := (Seq.mp.liftTree RankStages.derive).mp h
  have a := ((Seq.mp.liftTree construct).mp h).mp Seq.top
  exact ((((Seq.mp.liftTree RankColumns.convertFamily).mp r).mp Seq.top.weak).mp a).intro.intro.intro.proof

def allColumns : Tree (imp rankData (imp law (imp RankQuery.onCarrier
    (imp Columns.shared (imp lifts (Stage.allColumns Stage.localData)))))) := by
  let Γ := [lifts,Columns.shared,RankQuery.onCarrier,law,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak.weak.weak
  have l : Seq Γ law := Seq.top.weak.weak.weak
  have p := (((Seq.mp.liftTree pieces).mp h).mp l).mp Seq.top
  have t := ((Seq.mp.liftTree RankQuery.total).mp l).mp Seq.top.weak.weak
  exact ((((Seq.mp.liftTree Columns.build).mp t).mp Seq.top.weak).mp p).intro.intro.intro.intro.intro.proof

#check coordinate
#print axioms coordinate
#check fill
#print axioms fill
#print axioms allColumns
end LTF.C.Hilbert.RankFamily
