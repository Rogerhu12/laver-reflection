import LTF.C.GeometryCommon

/-! A diagonal test outside D cannot see an edge in a clean trace.
For the converse direction the lower level supplies the domain bound. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula
open Descent (edge)
open Height (clean D pairAt keep inSquare)
open CommonRank (piece pieceAt layer level)
open IdentityDiagonal (rankData)
set_option maxRecDepth 8192

private theorem freshDiag {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def inside := (RankCutSet.inside 7).change 126 D
private def square : Rule (pairAt 7) (iff inside (inSquare D)) := by
  have u : Seq [] (imp (pairAt 7) (iff inside (inSquare D))) :=
    (Seq.mp.liftTree (Tree.generalize 126 RankCutSet.square)).inst D (by decide)
  exact u.proof

private def supportPair : Rule (keep 7) inside := by
  let p := conj (inSquare D) (pairAt 7)
  have a : Seq [p] p := Seq.top
  have h := ((Seq.mp.liftTree square).mp a.second).second.mp a.first
  exact (Height.unpack [15,16] h (by decide)).intro.proof

private def support : Rule (clean 32) (imp (edge 32 15 16) (inSquare D)) := by
  let Γ := [edge 32 15 16,clean 32]
  have c : Seq Γ (clean 32) := Seq.top.weak
  have k : Seq Γ (imp (mem 7 32) (keep 7)) := c.inst 7 (by decide)
  have d : Seq Γ (inSquare D) := by
    apply Seq.obtainEx Seq.top _ (freshDiag (by decide)) (by decide)
    let p := conj (mem 7 32) (pairAt 7)
    have h : Seq (p::Γ) p := Seq.top
    have a := (Seq.mp.liftTree supportPair).mp (k.weak.mp h.first)
    exact ((Seq.mp.liftTree square).mp h.second).first.mp a
  exact d.intro.intro.proof

def diagonalBound : Rule (clean 32) (imp (edge 32 17 17) (mem 17 D)) := by
  let h := Tree.generalize 15 (Tree.generalize 16 support)
  let Γ := [edge 32 17 17,clean 32]
  have a : Seq Γ (imp (clean 32) (imp (edge 32 17 17) (conj (mem 17 D) (mem 17 D)))) :=
    ((Seq.mp.liftTree h).inst 17 (by decide)).inst 17 (by decide)
  exact ((a.mp Seq.top.weak).mp Seq.top).first.intro.intro.proof

def insideLevel : Rule rankData (imp (pieceAt 13 31 32) (imp (mem 17 31) (mem 17 D))) := by
  let Γ := [pieceAt 13 31 32,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have t : Seq Γ (imp (mem 31 D) (all 41 (imp (mem 41 31) (mem 41 D)))) :=
    ((Seq.mp.liftTree CoordinateSet.trans).mp h).inst 31 (by decide)
  have a := (Seq.mp.liftTree RankStages.derive).mp h
  have s : Seq Γ (imp (level 31) (mem 31 D)) := a.second.first.inst 31 (by decide +kernel)
  have u : Seq Γ (level 31) := by
    apply Seq.obtainEx Seq.top _ (freshDiag (by decide +kernel)) (by decide)
    exact Seq.witness 128 Seq.top.first
  have r : Seq Γ (imp (mem 17 31) (mem 17 D)) := (t.mp (s.mp u)).inst 17 (by decide)
  exact r.intro.intro.proof

private def at17 := conj (imp (edge 32 17 17) (edge 13 17 17))
  (imp (mem 17 31) (imp (edge 13 17 17) (edge 32 17 17)))

private def onPiece : Rule rankData (imp (pieceAt 13 31 32) (all 17 at17)) := by
  let Γ := [pieceAt 13 31 32,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have s : Seq Γ (piece 13 31 32) :=
    Seq.obtainEx Seq.top Seq.top.second (freshDiag (by decide +kernel)) (by decide)
  have t : Seq Γ (imp (conj (mem 17 D) (mem 17 D))
      (iff (edge 32 17 17) (conj (conj (mem 17 31) (mem 17 31)) (edge 13 17 17)))) :=
    (s.second.inst 17 (by decide)).inst 17 (by decide)
  have f : Seq (edge 32 17 17::Γ) (edge 13 17 17) := by
    have b := ((Seq.mp.liftTree diagonalBound).mp s.first.weak).mp Seq.top
    exact ((t.weak.mp (Seq.pair b b)).first.mp Seq.top).second
  have v := ((Seq.mp.liftTree insideLevel).mp h).mp Seq.top
  have r : Seq (edge 13 17 17::mem 17 31::Γ) (edge 32 17 17) := by
    have b : Seq (edge 13 17 17::mem 17 31::Γ) (mem 17 D) := v.weak.weak.mp Seq.top.weak
    exact (t.weak.weak.mp (Seq.pair b b)).second.mp (Seq.pair (Seq.pair Seq.top.weak Seq.top.weak) Seq.top)
  exact (Seq.gen 17 (Seq.pair f.intro r.intro.intro) (freshDiag (by decide +kernel))).intro.intro.proof

private def forRows : Rule (conj rankData cutsLaw) Diagonal.restricts := by
  let p := conj rankData cutsLaw
  have h : Seq [Diagonal.seg,p] p := Seq.top.weak
  have a := ((Seq.mp.liftTree segPiece).mp h.second).mp Seq.top
  have d := ((Seq.mp.liftTree onPiece).mp h.first).mp a
  have w := Seq.gen 32 d.intro (freshDiag (by decide +kernel))
  have z := Seq.gen 31 w (freshDiag (by decide +kernel))
  exact (Seq.gen 13 z (freshDiag (by decide +kernel))).intro.proof

def restrictDiagonal : Rule system Diagonal.restricts := by
  have h : Seq [system] system := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first.first
  have a := (Seq.mp.liftTree rank).mp c
  exact ((Seq.mp.liftTree forRows).mp (Seq.pair a h.second.second)).intro.proof

#print axioms restrictDiagonal
end LTF.C.Hilbert.C2.Geometry
