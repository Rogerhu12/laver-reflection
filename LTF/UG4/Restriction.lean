import LTF.UG4.Visibility

/-! Project the actual segment, keeping the rank witness for the
action rule. In the two directions use cleanliness of different graphs. -/
namespace LTF.UG4
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open LTF.U1.Geometry (powers system carrierData cutsLaw traces pieceAt piece layer)
open Descent (edge)
open Prefix (fresh)
set_option maxRecDepth 8192

namespace Segments
def entry := conj (edge 58 13 19) (edge 19 31 32)
def witness := pieceAt 13 31 32
def reading := all 13 (all 31 (all 32 (imp Diagonal.seg (conj (Stage.elt 13) witness))))

def decode : Rule cutsLaw reading := by
  have h : Seq [entry,cutsLaw] cutsLaw := Seq.top.weak
  have d : Seq [entry,cutsLaw] entry := Seq.top
  have a : Seq [entry,cutsLaw] (imp (edge 58 13 19) (conj (Stage.elt 13)
      (all 112 (all 113 (iff (edge 19 112 113) (pieceAt 13 112 113)))))) :=
    (h.inst 13 (by decide)).inst 19 (by decide)
  have e := a.mp d.first
  have t : Seq [entry,cutsLaw] (iff (edge 19 31 32) witness) :=
    (e.second.inst 31 (by decide)).inst 32 (by decide)
  have v := (Height.unpack [19] (Seq.pair e.first (t.first.mp d.second)) (by decide)).intro
  have y := Seq.gen 32 v (fresh (by decide))
  exact (Seq.gen 13 (Seq.gen 31 y (fresh (by decide))) (fresh (by decide))).intro.proof

def cleanTrace : Rule traces (all 13 (imp (Stage.elt 13) (Height.clean 13))) := by
  have h : Seq [traces] traces := Seq.top
  have d : Seq [traces] (iff (Stage.elt 13) (conj (Height.clean 13)
      (ex 111 (conj (mem 111 Height.pool) (Height.describes 30 13 111))))) :=
    h.inst 13 (by decide)
  have s := (d.first.weak.mp Seq.top).first
  exact (Seq.gen 13 s.intro (fresh (by decide))).intro.proof

def body := conj (layer 128 31) (piece 13 31 32)
def getPiece : Rule witness (piece 13 31 32) :=
  forgetOne 128 (by decide) (Seq.top (Γ := []) (p := body)).second.intro.proof

def data := conj (Height.clean 13) (piece 13 31 32)
def test := conj (imp (edge 32 17 17) (edge 13 17 17))
  (imp (mem 17 31) (imp (edge 13 17 17) (edge 32 17 17)))

def compare : Rule data (all 17 test) := by
  have h : Seq [data] data := Seq.top
  have a : Seq [data] (imp (conj (mem 17 30) (mem 17 30))
      (iff (edge 32 17 17) (conj (conj (mem 17 31) (mem 17 31)) (edge 13 17 17)))) :=
    (h.second.second.inst 17 (by decide)).inst 17 (by decide)
  have s : Seq [data] (imp (Height.clean 32) (imp (edge 32 17 17) (mem 17 30))) :=
    (Seq.mp.liftTree Visible.diag).inst 32 (by decide)
  have y : Seq [data] (imp (Height.clean 13) (imp (edge 13 17 17) (mem 17 30))) :=
    (Seq.mp.liftTree Visible.diag).inst 13 (by decide)
  have p := (s.mp h.second.first).weak.mp Seq.top
  have f := ((a.weak.mp (Seq.pair p p)).first.mp Seq.top).second
  have q : Seq [edge 13 17 17,mem 17 31,data] (mem 17 30) :=
    (y.mp h.first).weak.weak.mp Seq.top
  have b : Seq [edge 13 17 17,mem 17 31,data] (edge 32 17 17) :=
    (a.weak.weak.mp (Seq.pair q q)).second.mp
      (Seq.pair (Seq.pair Seq.top.weak Seq.top.weak) Seq.top)
  exact (Seq.gen 17 (Seq.pair f.intro b.intro.intro) (fresh (by decide))).intro.proof

def facts := conj (all 13 (imp (Stage.elt 13) (Height.clean 13))) reading

def finish : Rule facts Diagonal.restricts := by
  have h : Seq [Diagonal.seg,facts] facts := Seq.top.weak
  have s := h.second.spec.spec.spec.mp Seq.top
  have d := Seq.pair (h.first.spec.mp s.first) ((Seq.mp.liftTree getPiece).mp s.second)
  have u := ((Seq.mp.liftTree compare).mp d).intro
  have v := Seq.gen 32 u (fresh (by decide))
  exact (Seq.gen 13 (Seq.gen 31 v (fresh (by decide))) (fresh (by decide))).intro.proof
end Segments

def restrictDiagonal : Rule system Diagonal.restricts := by
  have h : Seq [system] system := Seq.top
  have c : Seq [system] carrierData := h.first.first.first.first.first.first.first
  have t := (Seq.mp.liftTree Segments.cleanTrace).mp c.second.first
  have r := (Seq.mp.liftTree Segments.decode).mp h.second.second
  exact ((Seq.mp.liftTree Segments.finish).mp (Seq.pair t r)).intro.proof
end LTF.UG4
