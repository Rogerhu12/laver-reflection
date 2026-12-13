import LTF.UG2.HighOverlap

/-! Agreement with the lifted piece for every lookup at the two
test coordinates. Keep the actual restriction of the pool member
for transfer and return to the original pool member only at entries
whose source has been located in D. -/
namespace LTF.UG2.HighWindow
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (layered layer piece pieceAt coords carrierData agrees valid)
open Height (F D V i cell inSquare)
open Descent (edge)
open Focus (sub)
open Agreement (level)
open Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def mapped := conj layered (conj behavior (agrees F 73))
private def seen := conj (edge F 117 V) (edge F 118 Height.B)
private def known := conj Column.inputs (conj (layer 116 117)
  (conj (piece 41 117 118) seen))
private def background := conj mapped (conj known (sub D V))
private def answer := iff (cell Height.B) (cell 18)
private def left := conj (layer 128 121) (piece 41 121 17)
private def position := conj (pieceAt 41 121 17) (inSquare 121)
private def ctx := [left,position,Height.available,inSquare D,background]

private def observed : Seq ctx values := by
  have h : Seq ctx background := Seq.top.weak.weak.weak.weak
  have e : Seq ctx Height.available := Seq.top.weak.weak
  have p : Seq ctx position := Seq.top.weak
  have u := h.first.second.second
  have j := h.second.first.first.second
  have k := h.second.first.second.second.second
  have t : Seq ctx (imp (pieceAt 41 121 17) (mem 17 D)) :=
    (((Seq.mp.liftTree Column.Square.pieceMem).mp h.first.first).inst 41
      (by decide +kernel)).spec.inst 17 (by decide +kernel)
  have a : Seq ctx (iff (edge F 117 V) (edge 73 117 V)) :=
    ((u.inst 117 (by decide)).mp j.first).inst V (by decide)
  have b : Seq ctx (iff (edge F 118 Height.B) (edge 73 118 Height.B)) :=
    ((u.inst 118 (by decide)).mp j.second).inst Height.B (by decide)
  have c : Seq ctx (iff (edge F 17 18) (edge 73 17 18)) :=
    ((u.inst 17 (by decide)).mp (t.mp p.first)).inst 18 (by decide)
  exact Seq.pair (a.first.mp k.first) (Seq.pair (b.first.mp k.second) (c.first.mp e.second))

private def localRead : Seq ctx answer := by
  have h : Seq ctx background := Seq.top.weak.weak.weak.weak
  have q : Seq ctx (inSquare D) := Seq.top.weak.weak.weak
  have p : Seq ctx position := Seq.top.weak
  have r : Seq ctx left := Seq.top
  have a : Seq ctx (level 117) := by
    apply Seq.deny h.second.first.second.first.weak
    exact (Seq.top (p := all 128 (neg (layer 128 117)))).inst 116 (by decide +kernel)
  have v : Seq ctx (inSquare V) := Seq.pair
    ((h.second.second.inst 15 (by decide)).mp q.first)
    ((h.second.second.inst 16 (by decide)).mp q.second)
  have u := (Seq.mp.liftTree compareCuts).mp (Seq.pair h.first.first h.first.second.first)
  have b := u.mp (Seq.pair a (Seq.witness 128 r.first))
  have c := b.mp (Seq.pair h.second.first.second.second.first r.second)
  exact (c.mp observed).mp (Seq.pair v p.second)

private def readPair : Rule background (imp (coords 41) Height.compatible) := by
  let Γ := [Height.available,inSquare D,coords 41,background]
  have h : Seq Γ background := Seq.top.weak.weak.weak
  have c : Seq Γ (coords 41) := Seq.top.weak.weak
  have e : Seq Γ Height.available := Seq.top
  have v := ((Seq.mp.liftTree Joint.same).mp h.first.first).mp c
  have b : Seq Γ (ex 121 position) := (v.spec.spec.mp Seq.top.weak).first.mp e.first
  have d : Seq Γ answer := by
    apply Seq.obtainEx b _ (fresh (by decide +kernel)) (by decide)
    have w : Seq (position::Γ) position := Seq.top
    apply Seq.obtainEx w.first _ (fresh (by decide +kernel)) (by decide)
    have r : Seq (left::position::Γ) (imp (inSquare D) (imp Height.available
        (imp position (imp left answer)))) :=
      (Seq.mp.liftTree localRead.intro.intro.intro.intro.intro.proof).mp h.weak.weak
    exact (((r.mp Seq.top.weak.weak.weak).mp e.weak.weak).mp w.weak).mp Seq.top
  have x := Seq.gen 17 (Seq.gen 18 d.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))
  have y := Seq.gen 15 (Seq.gen 16 x.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))
  exact y.intro.intro.proof

private def inputs := conj layered (conj Column.actual (conj known (sub D V)))
private def selected : Rule inputs (imp (coords 41) Height.compatible) := by
  have h : Seq [inputs] inputs := Seq.top
  have t : Seq [inputs] (imp (conj layered ((valid 108 1).change 107 290))
      (behavior.change 73 108)) :=
    (((Seq.mp.liftTree (.generalize 73 (.generalize 106 (.generalize 107 tested)))).inst
      108 (by decide +kernel)).inst 1 (by decide +kernel)).inst 290 (by decide +kernel)
  have s : Seq [inputs] (imp (background.change 73 108) (imp (coords 41) Height.compatible)) :=
    (Seq.mp.liftTree (.generalize 73 readPair)).inst 108 (by decide +kernel)
  have a := t.mp (Seq.pair h.first h.second.first.first)
  exact (s.mp (Seq.pair (Seq.pair h.first (Seq.pair a h.second.first.second))
    h.second.second)).intro.proof

def data := conj Column.premises (conj Column.sample (conj Small.high
  (conj Small.observations (conj (mem Height.K 290) (Absolute.room 290)))))

def agreement : Rule data (conj Height.filled Height.compatible) := by
  have h : Seq [data] data := Seq.top
  have l : Seq [data] layered := h.first.first.first.first.first.first
  have c := h.first.second.second.second
  have s := h.second.first
  have w := s.second.second.second
  have e := h.second.second.second.first
  have b := (Seq.mp.liftTree large).mp (Seq.pair l
    (Seq.pair h.second.second.first.first w.second.second.second.second.second))
  have f := (Seq.mp.liftTree Column.Square.totalF).mp
    (Seq.pair h.first.first.first.second s.first.first)
  have z := (Seq.mp.liftTree filled).mp (Seq.pair l (Seq.pair c f))
  have k : Seq [data] known := Seq.pair s.second.second.first
    (Seq.pair w.first (Seq.pair w.second.second.first
      (Seq.pair e.second.second.second.second e.second.first)))
  have a : Seq [data] inputs := Seq.pair l (Seq.pair s.second.first (Seq.pair k b))
  exact (Seq.pair z (((Seq.mp.liftTree selected).mp a).mp c)).intro.proof

end LTF.UG2.HighWindow
