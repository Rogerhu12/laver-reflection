import LTF.C.CommonRank
import LTF.C.IdentityDiagonal
import LTF.C.InternalCut

/-! Rank-stage data supply both power bounds and subset closure.
The coordinate law is read at a single edge, so no nonempty support
or simultaneous selection of ranks is assumed. -/
namespace LTF.C.Hilbert.RankRange
open Formula CommonRank
open IdentityDiagonal (smallLimit smallStage rankData)
open Height (D gamma segments inSquare)
open Descent (edge)
open SegmentRange (powers subsets supported)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def base := conj OpenB.low OpenB.domainStage
private def atDomain : Tree (imp base
    (conj (RankPower.exactPower.change 31 3) (LevelSubset.result.change 31 3))) := by
  have h : Seq [base] base := Seq.top
  have a := ((Seq.mp.liftTree InternalCut.domain).mp h).first
  have b := ((Seq.mp.liftTree FixedCut.domain).mp h).second.first
  exact (Seq.pair a b).intro.proof

private def exactPower := RankPower.exactPower.change 31 D
private def boundPower : Tree (imp exactPower powers) := by
  let Γ := [mem 60 D,exactPower]
  have h : Seq Γ exactPower := Seq.top.weak
  have p : Seq Γ (ex 62 (conj (mem 62 D) (RankPower.cover 60 62))) := by
    apply Seq.obtainEx (h.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    let q := conj (mem 62 D) RankPower.isPower
    have e : Seq (q::Γ) q := Seq.top
    have c := Seq.gen 55 e.second.spec.second (fresh (by decide))
    exact Seq.witness 62 (Seq.pair e.first c)
  have t : Seq Γ (ex 61 (conj (mem 61 D) (RankPower.cover 60 61))) := Alpha.convert p (by decide)
  exact (Seq.gen 60 t.intro (fresh (by decide))).intro.proof

def closure : Tree (imp rankData (conj powers subsets)) := by
  have h : Seq [rankData] (conj smallLimit smallStage) := ⟨IdentityDiagonal.localRank⟩
  have u : Seq [rankData] (imp (conj smallLimit smallStage) (conj exactPower subsets)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 atDomain))).inst gamma
      (by decide)).inst D (by decide)
  have s := u.mp h
  exact (Seq.pair ((Seq.mp.liftTree boundPower).mp s.first) s.second).intro.proof

private def cutAt := pieceAt 115 126 17
private def restrictTo := piece 115 126 17
private def needed := conj (mem 126 D) (conj (Height.clean 17)
  (Height.tests D (imp (Height.cell 17) (inSquare 126))))

private def getPiece : Tree (imp cutAt restrictTo) := by
  have x : Seq [cutAt] cutAt := Seq.top
  have d : Seq [cutAt] restrictTo := Seq.obtainEx x Seq.top.second
    (fresh (by decide +kernel)) (by decide)
  exact d.intro.proof

private def fromPiece : Tree (imp below (imp cutAt needed)) := by
  let Γ := [cutAt,below]
  have a : Seq Γ cutAt := Seq.top
  have b : Seq Γ below := Seq.top.weak
  have s := (Seq.mp.liftTree getPiece).mp a
  have k : Seq Γ (level 126) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 128 Seq.top.first
  have p : Seq Γ (Height.tests D (imp (Height.cell 17) (inSquare 126))) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    have y := s.second.spec.spec.weak.mp (Seq.top : Seq (inSquare D::Γ) (inSquare D))
    exact Seq.intro (y.first.weak.mp Seq.top).first
  exact (Seq.pair (b.spec.mp k) (Seq.pair s.first p)).intro.intro.proof

def support : Tree (imp below (imp (coords 115) supported)) := by
  let Γ := [edge segments 15 17,coords 115,below]
  have h : Seq Γ (coords 115) := Seq.top.weak
  have b : Seq Γ below := Seq.top.weak.weak
  have e : Seq Γ (iff (edge segments 15 17) (ex 126 (side 15 126))) :=
    (h.inst 15 (by decide +kernel)).inst 17 (by decide +kernel)
  have r : Seq Γ (ex 126 needed) := by
    apply Seq.obtainEx (e.first.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 126 (((Seq.mp.liftTree fromPiece).mp b.weak).mp Seq.top.first)
  have x : Seq Γ (ex 60 (conj (mem 60 D) SegmentRange.small)) :=
    (Seq.mp.liftTree (Alpha.sound 3 (ex 126 needed)
      (ex 60 (conj (mem 60 D) SegmentRange.small)) (by decide +kernel))).mp r
  have v := Seq.gen 17 x.intro (fresh (by decide +kernel))
  exact (Seq.gen 15 v (fresh (by decide +kernel))).intro.intro.proof

def rangeLaw : Tree (imp rankData (imp below (imp (coords 115) SegmentQuery.rangeLaw))) := by
  let Γ := [coords 115,below,rankData]
  have h : Seq Γ rankData := Seq.top.weak.weak
  have t := (Seq.mp.liftTree closure).mp h
  have a := ((Seq.mp.liftTree support).mp Seq.top.weak).mp (Seq.top : Seq Γ (coords 115))
  exact ((((Seq.mp.liftTree SegmentRange.derive).mp t.first).mp t.second).mp a).intro.intro.intro.proof

#print axioms closure
#print axioms rangeLaw
end LTF.C.Hilbert.RankRange
