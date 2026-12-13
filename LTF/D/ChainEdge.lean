import LTF.D.ChainWitness

/-! Transitivity of the coded edge at a uniform internal height. -/
namespace LTF.D.Internal.Exact

open Laver.Arith
open Laver.Arith.Term (var num)
open LTF.D.Internal.Supply (tableOK column edge)
open LTF.D.Internal.Coordinates (endReads targetRead edgeGap)
variable {n : Nat} {Γ : Context n} {H s M x y z t U V W : Term n}

theorem chainReadings (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (r : Proof Γ (readF s U H t))
    (m : Proof Γ (readF s V (num 0) y)) (k : Proof Γ (readF s W (num 0) z)) :
    Proof Γ (edge H s M U W) := by
  have b := beforeEdge d.mid d.right d.last (zeroBound H) (zeroBound H) m k
  exact putEdge l r k (ltTrans (edgeGap d.first r m) b) (chainFamily d l m)

theorem chainFromSource (d : TwoEdges Γ H s M U V W)
    (l : Proof Γ (readF s U (num 0) x)) (r : Proof Γ (readF s U H t)) :
    Proof Γ (edge H s M U W) := by
  let p := readF s.lift V.lift (num 0) (var 0)
  let q := readF s.lift.lift W.lift.lift (num 0) (var 0)
  apply Proof.exE (p := p) (targetRead d.first)
  rw [edgeLift]
  apply Proof.exE (p := q) (targetRead (d.under p).last)
  rw [edgeLift]
  exact chainReadings (y := var 1) (z := var 0) ((d.under p).under q)
    ((shiftRead ((shiftRead l).more p)).more q) ((shiftRead ((shiftRead r).more p)).more q)
    ((shiftRead (Proof.here p (raiseCtx Γ))).more q) (Proof.here q _)

theorem chainEdge (levels : Proof Γ (allLevels n)) (f : Proof Γ (tableOK s M))
    (u : Proof Γ (column H s U)) (v : Proof Γ (column H s V)) (w : Proof Γ (column H s W))
    (h : Proof Γ (edge H s M U V)) (k : Proof Γ (edge H s M V W)) :
    Proof Γ (edge H s M U W) := by
  let q := Form.and (readF s.lift.lift U.lift.lift (num 0) (var 1))
    (readF s.lift.lift U.lift.lift H.lift.lift (var 0))
  let p := Form.ex q
  have d : TwoEdges Γ H s M U V W := ⟨levels, f, u, v, w, h, k⟩
  apply Proof.exE (p := p) (endReads h)
  rw [edgeLift]
  apply Proof.exE (p := q) (Proof.here p (raiseCtx Γ))
  rw [edgeLift]
  have j := Proof.here q (raiseCtx (p :: raiseCtx Γ))
  exact chainFromSource (x := var 1) (t := var 0) ((d.under p).under q) j.fst j.snd

end LTF.D.Internal.Exact
