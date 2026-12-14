import LTF.UG4.Points

namespace LTF.UG4.Common
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.U1.Geometry (system powers carrierData fullRow piece pieceAt layer rows cutsLaw)
open LTF.C.Hilbert.Formula
open Descent (edge)
open EntryCanon (query)
open LTF.UG4.Prefix (canon fresh inLevel)
set_option maxRecDepth 8192

def picked := conj (layer 128 31) (conj (mem 31 30) (conj (mem 14 31) (mem 16 31)))
def pick := all 14 (all 16 (imp (conj (mem 14 30) (mem 16 30)) (ex 31 (ex 128 picked))))
def small := conj (piece 13 31 32) (mem 32 30)
def slice := all 13 (all 31 (imp (mem 31 30) (ex 32 small)))

def mapping := Tuple.maps 53 30 91
def typed : Rule powers mapping := by
  have h : Seq [powers] powers := Seq.top
  have c : Seq [powers] carrierData := h.first.first.first.first.first.first
  have d : Seq [powers] mapping :=
    (Seq.mp.liftTree (Alpha.sound 64 _ _ (by decide))).mp c.first.first.second.second.first.first
  exact d.intro.proof

def domain : Rule mapping (all 14 (all 16 (imp (edge 53 14 16) (mem 14 30)))) := by
  let t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have a : Seq [mapping] (imp mapping (imp (query 53 14 46) (mem 14 30))) :=
    (((((Seq.mp.liftTree t).inst 53 (by decide)).inst 30 (by decide)).inst 91
      (by decide)).inst 14 (by decide)).inst 46 (by decide)
  have q : Seq [mapping] (iff (query 53 14 46) (edge 53 14 46)) :=
    (((Seq.mp.liftTree canon).inst 53 (by decide)).inst 14 (by decide)).inst 46 (by decide)
  have b := Seq.intro ((a.mp Seq.top).weak.mp (q.second.weak.mp Seq.top))
  have c := Seq.gen 14 (Seq.gen 46 b (fresh (by decide))) (fresh (by decide))
  have u : Seq [mapping] (all 14 (all 16 (imp (edge 53 14 16) (mem 14 30)))) :=
    Alpha.convert c (by decide)
  exact u.intro.proof

def image : Rule mapping (all 32 (imp (mem 32 30) (ex 33 (edge 53 32 33)))) := by
  have h : Seq [mapping] mapping := Seq.top
  have t : Seq [mapping] (imp (mem 32 30) (ex 37 (conj (query 53 32 37)
      (all 38 (imp (query 53 32 38) (eq 37 38)))))) := h.first.second.inst 32 (by decide)
  have q : Seq [mapping] (iff (query 53 32 37) (edge 53 32 37)) :=
    (((Seq.mp.liftTree canon).inst 53 (by decide)).inst 32 (by decide)).inst 37 (by decide)
  have k : Seq [mem 32 30,mapping] (ex 37 (edge 53 32 37)) := by
    apply Seq.obtainEx (t.weak.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 (q.first.weak.weak.mp Seq.top.first)
  have z : Seq [mem 32 30,mapping] (ex 33 (edge 53 32 33)) := Alpha.convert k (by decide)
  exact (Seq.gen 32 z.intro (fresh (by decide))).intro.proof

def rowData := conj fullRow (conj rows cutsLaw)
def row : Rule rowData (all 13 (all 15 (imp (edge 54 13 15)
    (all 31 (all 32 (imp (pieceAt 13 31 32) Diagonal.seg)))))) := by
  let Γ := [pieceAt 13 31 32,edge 54 13 15,rowData]
  have h : Seq Γ rowData := Seq.top.weak.weak
  have a : Seq Γ (iff (edge 54 13 15) (conj (Stage.elt 13) (Stage.mul 50 13 15))) :=
    (h.first.inst 13 (by decide)).inst 15 (by decide)
  have r : Seq Γ (imp (Stage.elt 13) (ex 111 (conj (edge 58 13 111)
      (all 112 (imp (edge 58 13 112) (eq 111 112)))))) := h.second.first.inst 13 (by decide)
  have e : Seq Γ (ex 19 (edge 58 13 19)) := by
    have z : Seq Γ (ex 111 (edge 58 13 111)) := by
      apply Seq.obtainEx (r.mp (a.first.mp Seq.top.weak).first) _ (fresh (by decide +kernel)) (by decide)
      exact Seq.witness 111 Seq.top.first
    exact Alpha.convert z (by decide)
  have k : Seq Γ (imp (edge 58 13 19) (conj (Stage.elt 13)
      (all 112 (all 113 (iff (edge 19 112 113) (pieceAt 13 112 113)))))) :=
    (h.second.second.inst 13 (by decide)).inst 19 (by decide)
  have d : Seq Γ Diagonal.seg := by
    apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide)
    have g : Seq (edge 58 13 19::Γ) (iff (edge 19 31 32) (pieceAt 13 31 32)) :=
      ((k.weak.mp Seq.top).second.inst 31 (by decide)).inst 32 (by decide)
    exact Seq.witness 19 (Seq.pair Seq.top (g.second.mp Seq.top.weak))
  have f := Seq.gen 31 (Seq.gen 32 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 13 (Seq.gen 15 f.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def premise := conj rowData (conj mapping (conj inLevel (conj pick slice)))
private def ctx := [Right.linked,premise]
private def result := Diagonal.block Diagonal.chosen
private def fromCut : Seq (small::picked::ctx) result := by
  let Γ := small::picked::ctx
  have h : Seq Γ premise := Seq.top.weak.weak.weak
  have l : Seq Γ Right.linked := Seq.top.weak.weak
  have p : Seq Γ picked := Seq.top.weak
  have s : Seq Γ small := Seq.top
  have a : Seq Γ (pieceAt 13 31 32) := Seq.witness 128 (Seq.pair p.first s.first)
  have b := (((Seq.mp.liftTree row).mp h.first).spec.spec.mp l.first).spec.spec.mp a
  have e := ((Seq.mp.liftTree image).mp h.second.first).spec.mp s.second
  apply Seq.obtainEx e _ (fresh (by decide +kernel)) (by decide)
  exact Seq.witness 31 (Seq.witness 32 (Seq.witness 33 (Seq.pair p.second.second.first.weak
    (Seq.pair p.second.second.second.weak (Seq.pair b.weak Seq.top)))))

private def fromLayer : Seq (picked::ctx) result := by
  have h : Seq (picked::ctx) premise := Seq.top.weak.weak
  have p : Seq (picked::ctx) picked := Seq.top
  have e := h.second.second.second.second.spec.spec.mp p.second.first
  exact Seq.obtainEx e fromCut (fresh (by decide +kernel)) (by decide)

def finish : Rule premise Diagonal.common := by
  have h : Seq ctx premise := Seq.top.weak
  have l : Seq ctx Right.linked := Seq.top
  have a := ((Seq.mp.liftTree domain).mp h.second.first).spec.spec.mp l.second.first
  have b : Seq ctx (imp (mem 16 27) (mem 16 30)) := h.second.second.first.inst 16 (by decide)
  have e := h.second.second.second.first.spec.spec.mp (Seq.pair a (b.mp l.second.second))
  have d : Seq ctx result := (Height.unpack [31,128] fromLayer (by decide +kernel)).intro.mp e
  have u := Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 13 (Seq.gen 14 u (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def assemble (p : Rule powers pick) (s : Rule powers slice) : Rule system Diagonal.common := by
  have h : Seq [system] system := Seq.top
  have r := h.first
  have a : Seq [system] rowData := Seq.pair r.first.second.first h.second
  have b := (Seq.mp.liftTree typed).mp r
  have c := (Seq.mp.liftTree Prefix.inside).mp r
  have d := Seq.pair ((Seq.mp.liftTree p).mp r) ((Seq.mp.liftTree s).mp r)
  exact ((Seq.mp.liftTree finish).mp (Seq.pair a (Seq.pair b (Seq.pair c d)))).intro.proof

end LTF.UG4.Common
