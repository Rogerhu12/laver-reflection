import LTF.C.GeometryCommon
import LTF.C.CarrierEnds

/-! Left action of the identity. The clean right factor itself realizes
the output, using a single rank containing both query coordinates. -/
namespace LTF.C.Hilbert.C2.Geometry.IdAction
open Formula
open Descent (I edge)
open Stage (mul elt)
open Height (D inSquare pairAt describes tests cell)
open IdentityDiagonal (rankData)
open CommonRank (pieceAt level acts)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def basis := conj rankData (conj identity (describes D I 92))
private def hit := conj (pairAt 13) (edge I 17 13)
private def item := conj (pieceAt 115 126 17) (conj (inSquare 126) hit)
private def positive := Height.block [126,17,13] item
private def withPair (s : Nat) := conj (mem 13 s) (pairAt 13)

private def membership : Rule basis (imp (mem 17 D) (imp (mem 13 D) (iff (edge I 17 13) (mem 13 17)))) := by
  let Γ := [mem 13 D,mem 17 D,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  have x : Seq Γ (mem 17 D) := Seq.top.weak
  have u : Seq Γ (imp (conj (mem 17 D) (mem 13 D))
      (iff (edge I 17 13) (ex 18 (conj (edge 92 17 18) (mem 13 18))))) :=
    (h.second.second.inst 17 (by decide)).inst 13 (by decide)
  have t := u.mp (Seq.pair x Seq.top)
  have y : Seq Γ (imp (mem 17 D) (edge 92 17 17)) := h.second.first.second.inst 17 (by decide)
  have v : Seq Γ (imp (edge 92 17 18) (eq 18 17)) :=
    ((((Seq.mp.liftTree IdentityDiagonal.unique).mp h.second.first).inst 17 (by decide)).mp x).inst 18 (by decide)
  have a : Seq (edge I 17 13::Γ) (mem 13 17) := by
    apply Seq.obtainEx (t.first.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    let p := conj (edge 92 17 18) (mem 13 18)
    have w : Seq (p::edge I 17 13::Γ) p := Seq.top
    exact eqMove (v.weak.weak.mp w.first) w.second (by decide)
  have b : Seq (mem 13 17::Γ) (edge I 17 13) := by
    apply t.second.weak.mp
    let p := all 18 (neg (conj (edge 92 17 18) (mem 13 18)))
    have n : Seq (p::mem 13 17::Γ) p := Seq.top
    exact Seq.deny (Seq.pair (y.mp x).weak.weak Seq.top.weak) (n.inst 17 (by decide))
  exact (Seq.pair a.intro b.intro).intro.intro.intro.proof

private def pairIn : Rule (cell D) (imp (pairAt 13) (mem 13 D)) := by
  let Γ := [pairAt 13,cell D]
  have t : Seq Γ (cell D) := Seq.top.weak
  have r : Seq Γ (mem 13 D) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    let p := conj (mem 7 D) (pairAt 7)
    have a : Seq (p::Γ) p := Seq.top
    exact eqMove (((Seq.mp.liftTree PairExt.unique).mp a.second).mp Seq.top.weak) a.first (by decide)
  exact r.intro.intro.proof

private def compare : Rule basis (imp (inSquare D) (imp (pieceAt 115 126 17)
    (iff (cell 17) (ex 13 hit)))) := by
  let Γ := [pieceAt 115 126 17,inSquare D,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  let z := Tree.generalize 13 (Tree.generalize 31 (Tree.generalize 32 pieceSmall))
  have k : Seq Γ (imp rankData (imp (pieceAt 115 126 17) (mem 17 D))) :=
    (((Seq.mp.liftTree z).inst 115 (by decide +kernel)).inst 126 (by decide +kernel)).inst 17 (by decide +kernel)
  have a := ((Seq.mp.liftTree membership).mp h).mp ((k.mp h.first).mp Seq.top)
  have c := (Seq.mp.liftTree IdentityDiagonal.cells).mp h.first
  have d := (Seq.mp.liftTree pairIn).mp (((Seq.mp.liftTree SegmentQuery.asCells).mp c).spec.spec.mp Seq.top.weak)
  have t : Seq Γ (iff (cell 17) (ex 13 (withPair 17))) := by
    have r : Seq [cell 17] (cell 17) := Seq.top
    have w : Seq [ex 13 (withPair 17)] (ex 13 (withPair 17)) := Seq.top
    exact Seq.mp.liftTree (Seq.pair (Alpha.convert r (q:=ex 13 (withPair 17)) (by decide)).intro
      (Alpha.convert w (q:=cell 17) (by decide)).intro).proof
  have f : Seq (cell 17::Γ) (ex 13 hit) := by
    apply Seq.obtainEx (t.first.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide)
    have r : Seq (withPair 17::cell 17::Γ) (withPair 17) := Seq.top
    have e := a.weak.weak.mp (d.weak.weak.mp r.second)
    exact Seq.witness 13 (Seq.pair r.second (e.second.mp r.first))
  have b : Seq (ex 13 hit::Γ) (cell 17) := by
    apply t.second.weak.mp
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide)
    have r : Seq (hit::ex 13 hit::Γ) hit := Seq.top
    have e := a.weak.weak.mp (d.weak.weak.mp r.first)
    exact Seq.witness 13 (Seq.pair (e.first.mp r.second) r.first)
  exact (Seq.pair f.intro b.intro).intro.intro.intro.proof

private def atCut : Rule (inSquare D) (imp (pieceAt 115 126 17)
    (iff (cell 17) (conj (inSquare 126) (cell 115)))) := by
  let Γ := [pieceAt 115 126 17,inSquare D]
  have h : Seq Γ (pieceAt 115 126 17) := Seq.top
  have d : Seq Γ (iff (cell 17) (conj (inSquare 126) (cell 115))) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide)
    let p := conj (CommonRank.layer 128 126) (CommonRank.piece 115 126 17)
    have k : Seq (p::Γ) p := Seq.top
    exact k.second.second.spec.spec.mp Seq.top.weak.weak
  exact d.intro.intro.proof

private def aligned : Rule basis (imp (inSquare D) (iff (cell 115) positive)) := by
  let Γ := [inSquare D,basis]
  have h : Seq Γ basis := Seq.top.weak
  have l := ((Seq.mp.liftTree compare).mp h).mp (Seq.top : Seq Γ (inSquare D))
  have m := (Seq.mp.liftTree atCut).mp (Seq.top : Seq Γ (inSquare D))
  have f : Seq (cell 115::Γ) positive := by
    have t := ((Seq.mp.liftTree RankSquare.common).mp h.first).mp (Seq.top : Seq Γ (inSquare D))
    apply Seq.obtainEx t.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    let p := conj (level 126) (inSquare 126)
    have s : Seq (p::cell 115::Γ) p := Seq.top
    apply Seq.obtainEx ((Seq.mp.liftTree RankCutSet.atLevel).mp s.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := pieceAt 115 126 17::p::cell 115::Γ
    have a : Seq Δ (pieceAt 115 126 17) := Seq.top
    have c := (m.weak.weak.weak.mp a).second.mp (Seq.pair s.second.weak Seq.top.weak.weak)
    have k := (l.weak.weak.weak.mp a).first.mp c
    apply Seq.obtainEx k _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 126 (Seq.witness 17 (Seq.witness 13
      (Seq.pair a.weak (Seq.pair s.second.weak.weak Seq.top))))
  have z : Seq (item::Γ) item := Seq.top
  have c := (l.weak.mp z.first).second.mp (Seq.witness 13 z.second.second)
  have b := ((m.weak.mp z.first).first.mp c).second
  exact (Seq.pair f.intro (Height.unpack [126,17,13] b (by decide +kernel)).intro).intro.intro.proof

def actsId : Rule carrierData (all 115 (imp (elt 115) (acts I 115 115))) := by
  let Γ := [elt 115,carrierData]
  have h : Seq Γ carrierData := Seq.top.weak
  have r := (Seq.mp.liftTree rank).mp h
  have i : Seq Γ identity := h.first.first.first.second.first
  have b : Seq Γ basis := Seq.pair r (Seq.pair i h.second.second.second.second.first.second)
  have x := (Seq.mp.liftTree aligned).mp b
  have y := Seq.gen 15 (Seq.gen 16 x (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have z : Seq Γ (tests D (iff (cell 115) (CommonRank.query I 115))) :=
    (Seq.mp.liftTree (FastAlpha.convert 256 (tests D (iff (cell 115) positive))
      (tests D (iff (cell 115) (CommonRank.query I 115))) (by decide +kernel))).mp y
  have t := ((h.second.first.inst 115 (by decide)).first.mp Seq.top).first
  exact (Seq.gen 115 (Seq.pair t z).intro (fresh (by decide +kernel))).intro.proof

def leftUnit : Rule products (all 41 (imp (elt 41) (mul I 41 41))) := by
  let Γ := [elt 41,products]
  have h : Seq Γ products := Seq.top.weak
  have v := (Seq.mp.liftTree unit).mp h.first
  have p := (Seq.mp.liftTree actsId).mp h.first
  have d : Seq Γ (imp (elt 41) (acts I 41 41)) := p.inst 41 (by decide +kernel)
  have m := ((h.second.inst I (by decide +kernel)).inst 41 (by decide +kernel)).mp (Seq.pair v Seq.top)
  have f : Seq Γ (iff (mul I 41 41) (acts I 41 41)) := m.inst 41 (by decide +kernel)
  exact (Seq.gen 41 (f.second.mp (d.mp Seq.top)).intro (fresh (by decide +kernel))).intro.proof

#check leftUnit
#print axioms leftUnit
end LTF.C.Hilbert.C2.Geometry.IdAction
