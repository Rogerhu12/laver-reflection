import LTF.C.GeometryOrbit
import LTF.C.MapIdentity

/-! Look up actual segment rows and supply one rank and one segment
image at the two arguments of the critical point step. -/
namespace LTF.C.Hilbert.C2.Geometry
open Formula LTF
open CommonRank (pieceAt piece level layer)
open IdentityDiagonal (rankData)
open Descent (edge)
open Stage (elt)
open Height (D)
open Diagonal (cuts seg chosen)
open Right (F linked)
open EntryCanon (query)
open Ordered (op)
set_option maxRecDepth 8192

private theorem freshCommon {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def readCut : Rule cutsLaw (imp (edge cuts 13 19)
    (iff (edge 19 31 32) (pieceAt 13 31 32))) := by
  let Γ := [edge cuts 13 19,cutsLaw]
  have h : Seq Γ cutsLaw := Seq.top.weak
  have k : Seq Γ (imp (edge cuts 13 19) (conj (elt 13)
      (all 112 (all 113 (iff (edge 19 112 113) (pieceAt 13 112 113)))))) :=
    (h.inst 13 (by decide +kernel)).inst 19 (by decide +kernel)
  have v : Seq Γ (iff (edge 19 31 32) (pieceAt 13 31 32)) :=
    ((k.mp Seq.top).second.inst 31 (by decide +kernel)).inst 32 (by decide +kernel)
  exact v.intro.intro.proof

def segPiece : Rule cutsLaw (imp seg (pieceAt 13 31 32)) := by
  let Γ := [seg,cutsLaw]
  have h : Seq Γ cutsLaw := Seq.top.weak
  have d : Seq Γ (pieceAt 13 31 32) := by
    apply Seq.obtainEx Seq.top _ (freshCommon (by decide +kernel)) (by decide +kernel)
    let p := conj (edge cuts 13 19) (edge 19 31 32)
    have a : Seq (p::Γ) p := Seq.top
    exact (((Seq.mp.liftTree readCut).mp h.weak).mp a.first).first.mp a.second
  exact d.intro.intro.proof

def pieceSeg : Rule (conj rows cutsLaw) (imp (elt 13) (imp (pieceAt 13 31 32) seg)) := by
  let Γ := [pieceAt 13 31 32,elt 13,conj rows cutsLaw]
  have h : Seq Γ (conj rows cutsLaw) := Seq.top.weak.weak
  have k : Seq Γ (pieceAt 13 31 32) := Seq.top
  let p := fun r => conj (edge cuts 13 r) (all 112 (imp (edge cuts 13 112) (eq r 112)))
  have v : Seq Γ (imp (elt 13) (ex 111 (p 111))) := h.first.inst 13 (by decide)
  have w : Seq Γ (ex 19 (p 19)) := Alpha.convert (v.mp Seq.top.weak) (by decide)
  have d : Seq Γ seg := by
    apply Seq.obtainEx w _ (freshCommon (by decide +kernel)) (by decide)
    have a : Seq (p 19::Γ) (p 19) := Seq.top
    have u := ((Seq.mp.liftTree readCut).mp h.second.weak).mp a.first
    exact Seq.witness 19 (Seq.pair a.first (u.second.mp k.weak))
  exact d.intro.intro.intro.proof

private def fGraph := MapRestriction.graph F D

def restrictedGraph : Rule restricts fGraph := by
  have h : Seq [restricts] restricts := Seq.top
  let f := OpenB.read (B.EmbeddingFormula.functionOn (53 : Fin 100) 30)
  exact ((Seq.mp.liftTree (Alpha.sound 64 f fGraph (by decide +kernel))).mp h.first).intro.proof

private def inputAt : Rule fGraph (imp (query F 14 39) (mem 14 D)) := by
  let Γ := [query F 14 39,fGraph]
  let g := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have j : Seq Γ (imp (op 16 37 38) (imp (op 16 14 39) (conj (eq 37 14) (eq 38 39)))) :=
    (((((Seq.mp.liftTree g).inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
      14 (by decide)).inst 39 (by decide)
  let p := conj (mem 16 F) (op 16 14 39)
  let q := conj (mem 37 D) (op 16 37 38)
  have f : Seq Γ fGraph := Seq.top.weak
  have k : Seq Γ (imp (mem 16 F) (ex 37 (ex 38 q))) := f.first.inst 16 (by decide)
  have d : Seq Γ (mem 14 D) := by
    apply Seq.obtainEx Seq.top _ (freshCommon (by decide)) (by decide)
    have a : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx (k.weak.mp a.first) _ (freshCommon (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (freshCommon (by decide)) (by decide)
    have b : Seq (q::ex 38 q::p::Γ) q := Seq.top
    have e := (j.weak.weak.weak.mp b.second).mp a.second.weak.weak
    exact eqMove e.first b.first rfl
  exact d.intro.intro.proof

/-- Convert to edge before using 16 as a free image coordinate. -/
def inputInD : Rule fGraph (imp (edge F 14 16) (mem 14 D)) := by
  let Γ := [edge F 14 39,fGraph]
  have f : Seq Γ fGraph := Seq.top.weak
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have c : Seq Γ (iff (query F 14 39) (edge F 14 39)) :=
    (((Seq.mp.liftTree g).inst F (by decide)).inst 14 (by decide)).inst 39 (by decide)
  have a := ((Seq.mp.liftTree inputAt).mp f).mp (c.second.mp Seq.top)
  have d : Seq [fGraph] (imp (edge F 14 16) (mem 14 D)) :=
    (Seq.gen 39 a.intro (freshCommon (by decide))).inst 16 (by decide)
  exact d.intro.proof

def segmentImage : Rule fGraph (imp (mem 32 D) (ex 33 (edge F 32 33))) := by
  let Γ := [mem 32 D,fGraph]
  have h : Seq Γ fGraph := Seq.top.weak
  let p := conj (query F 32 37) (all 38 (imp (query F 32 38) (eq 37 38)))
  have t : Seq Γ (imp (mem 32 D) (ex 37 p)) := h.second.inst 32 (by decide)
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have v : Seq Γ (iff (query F 32 37) (edge F 32 37)) :=
    (((Seq.mp.liftTree g).inst F (by decide)).inst 32 (by decide)).inst 37 (by decide)
  have u : Seq Γ (ex 37 (edge F 32 37)) := by
    apply Seq.obtainEx (t.mp Seq.top) _ (freshCommon (by decide)) (by decide)
    exact Seq.witness 37 (v.first.weak.mp Seq.top.first)
  have b : Seq Γ (ex 33 (edge F 32 33)) := Alpha.convert u (by decide)
  exact b.intro.proof

/-- Every piece is supported on a member of D and is itself in D. -/
def pieceSmall : Rule rankData (imp (pieceAt 13 31 32) (mem 32 D)) := by
  let Γ := [pieceAt 13 31 32,rankData]
  have h : Seq Γ rankData := Seq.top.weak
  have p : Seq Γ (pieceAt 13 31 32) := Seq.top
  have a := (Seq.mp.liftTree RankStages.derive).mp h
  have u : Seq Γ (imp (level 31) (mem 31 D)) := a.second.first.inst 31 (by decide +kernel)
  let g := Tree.generalize 115 (Tree.generalize 126 (Tree.generalize 125 CoordinateSet.bounded))
  have b : Seq Γ (imp rankData (imp (mem 31 D) (imp (piece 13 31 32) (mem 32 D)))) :=
    (((Seq.mp.liftTree g).inst 13 (by decide +kernel)).inst 31 (by decide +kernel)).inst
      32 (by decide +kernel)
  have d : Seq Γ (mem 32 D) := by
    apply Seq.obtainEx p _ (freshCommon (by decide +kernel)) (by decide)
    let k := conj (layer 128 31) (piece 13 31 32)
    have w : Seq (k::Γ) k := Seq.top
    have e := u.weak.mp (Seq.witness 128 w.first)
    exact (((b.mp h).weak).mp e).mp w.second
  exact d.intro.intro.proof

private def lowerPair := conj (level 31) (conj (mem 14 31) (mem 16 31))
private def sameRank : Rule rankData (imp (conj (mem 14 D) (mem 16 D)) (ex 31 lowerPair)) := by
  let Γ := [conj (mem 14 D) (mem 16 D),rankData]
  let q := ex 126 (conj (level 126) (conj (mem 14 126) (mem 16 126)))
  have b : Seq Γ (imp rankData (imp (conj (mem 14 D) (mem 16 D)) q)) :=
    (Seq.mp.liftTree (Tree.generalize 15 RankSquare.common)).inst 14 (by decide +kernel)
  have u := (b.mp Seq.top.weak).mp Seq.top
  exact ((Seq.mp.liftTree (Alpha.sound 4 q (ex 31 lowerPair) (by decide +kernel))).mp u).intro.intro.proof

private def makePiece : Rule (level 31) (ex 32 (pieceAt 13 31 32)) := by
  let q := ex 17 (pieceAt 13 31 17)
  let g := Tree.generalize 115 (Tree.generalize 126 RankCutSet.atLevel)
  have a : Seq [level 31] (imp (level 31) q) :=
    ((Seq.mp.liftTree g).inst 13 (by decide +kernel)).inst 31 (by decide +kernel)
  have b := Alpha.sound 6 q (ex 32 (pieceAt 13 31 32)) (by decide +kernel)
  exact ((Seq.mp.liftTree b).mp (a.mp Seq.top)).intro.proof

private def commonBase := conj rankData (conj fGraph (conj Stage.row (conj rows cutsLaw)))

private def commonStep : Rule commonBase Diagonal.common := by
  let Γ := [linked,commonBase]
  have h : Seq Γ commonBase := Seq.top.weak
  have v : Seq Γ linked := Seq.top
  have z : Seq Γ (imp (edge Right.L 13 15) (conj (elt 13) (Stage.mul Stage.g 13 15))) :=
    (h.second.second.first.inst 13 (by decide)).inst 15 (by decide)
  have carrier := (z.mp v.first).first
  have x := ((Seq.mp.liftTree inputInD).mp h.second.first).mp v.second.first
  have j : Seq Γ (imp (mem 16 27) (mem 16 D)) :=
    ((Seq.mp.liftTree IdentityDiagonal.level).mp h.first).inst 16 (by decide)
  have y := j.mp v.second.second
  have p := ((Seq.mp.liftTree sameRank).mp h.first).mp (Seq.pair x y)
  have cut := ((Seq.mp.liftTree pieceSeg).mp h.second.second.second).mp carrier
  have small := (Seq.mp.liftTree pieceSmall).mp h.first
  have image := (Seq.mp.liftTree segmentImage).mp h.second.first
  have d : Seq Γ (Diagonal.block chosen) := by
    apply Seq.obtainEx p _ (freshCommon (by decide +kernel)) (by decide)
    have a : Seq (lowerPair::Γ) lowerPair := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree makePiece).mp a.first) _
      (freshCommon (by decide +kernel)) (by decide)
    let Δ := pieceAt 13 31 32::lowerPair::Γ
    have b : Seq Δ (pieceAt 13 31 32) := Seq.top
    have s := cut.weak.weak.mp b
    have u := image.weak.weak.mp (small.weak.weak.mp b)
    apply Seq.obtainEx u _ (freshCommon (by decide +kernel)) (by decide)
    exact Seq.witness 31 (Seq.witness 32 (Seq.witness 33
      (Seq.pair a.second.first.weak.weak (Seq.pair a.second.second.weak.weak (Seq.pair s.weak Seq.top)))))
  have u := Seq.gen 16 d.intro (freshCommon (by decide +kernel))
  have w := Seq.gen 15 u (freshCommon (by decide +kernel))
  have t := Seq.gen 14 w (freshCommon (by decide +kernel))
  exact (Seq.gen 13 t (freshCommon (by decide +kernel))).intro.proof

def common : Rule system Diagonal.common := by
  have h : Seq [system] system := Seq.top
  have c := (Seq.mp.liftTree carrierLeft).mp h.first.first
  have a := (Seq.mp.liftTree rank).mp c
  have b := (Seq.mp.liftTree restrictedGraph).mp c.first.first.first.second.second
  have r := (Seq.mp.liftTree row).mp h.first.first
  have k : Seq [system] commonBase := Seq.pair a (Seq.pair b (Seq.pair r h.second))
  exact ((Seq.mp.liftTree commonStep).mp k).intro.proof

#print axioms segPiece
#print axioms pieceSeg
#print axioms common
end LTF.C.Hilbert.C2.Geometry
