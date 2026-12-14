import LTF.UG2.CommonLevel
import LTF.UG2.CommonSquare

/-! G18d. Build the five local readings out of one set of pieces.
Only the first and fourth arguments have to be read at the currently
tested pair. All three products in the triangle are read on entire levels. -/
namespace LTF.UG2.Window
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open TransferImage (value description pairs)
open CommonLevel (included nested small)
open Agreement (level localLaw wallet)
open Relation (fresh)

set_option maxRecDepth 8192

def descent := conj (level 60) (conj included nested)
def stream (x y t : Nat) := conj descent
  (conj (localLaw x) (conj (small y) (piece y 60 t)))

private def attach : Rule (conj (level 60) (piece 46 60 64)) (pieceAt 46 60 64) := by
  let p := conj (level 60) (piece 46 60 64)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (pieceAt 46 60 64) := by
    apply Seq.obtainEx h.first _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 128 (Seq.pair Seq.top h.second.weak)
  exact d.intro.proof

private def built : Rule (stream 41 46 64) (tests 60 (Focus.source 41 46 64)) := by
  let p := stream 41 46 64
  have h : Seq [p] p := Seq.top
  have e := (Seq.mp.liftTree attach).mp (Seq.pair h.first.first h.second.second.second)
  have t : Seq [p] (CommonLevel.bounds 41) :=
    Seq.pair h.first.first (Seq.pair h.first.second.first
      (Seq.pair h.first.second.second h.second.first))
  exact ((Seq.mp.liftTree CommonLevel.allSources).mp
    (Seq.pair t (Seq.pair h.second.second.first e))).intro.proof

private def reading (x y t : Nat) :=
  imp (stream x y t) (tests 60 (Focus.source x y t))
private def allRead : Seq [] (all 41 (all 46 (all 64 (reading 41 46 64)))) :=
  ⟨.generalize 41 (.generalize 46 (.generalize 64 built))⟩

private def right : Rule (stream 44 45 63) (tests 60 (Focus.source 44 45 63)) :=
  (((allRead.inst 44 (by decide +kernel)).inst 45 (by decide +kernel)).inst 63 (by decide +kernel)).proof

private def middle : Rule (stream 42 43 62) (tests 60 (Focus.source 42 43 62)) :=
  (((allRead.inst 42 (by decide +kernel)).inst 43 (by decide +kernel)).inst 62 (by decide +kernel)).proof

private def inner : Rule (stream 41 43 62) (tests 60 (Focus.source 41 43 62)) :=
  ((allRead.spec.inst 43 (by decide +kernel)).inst 62 (by decide +kernel)).proof

def other := descent.change 60 61
def far := (stream 41 42 65).change 60 61
private def outer : Rule far (tests 61 ((Focus.source 41 42 65).change 60 61)) := by
  have h : Seq [] (reading 41 42 65) :=
    (allRead.spec.inst 42 (by decide +kernel)).inst 65 (by decide +kernel)
  have m : Seq [] (all 60 (reading 41 42 65)) := ⟨.generalize 60 h.proof⟩
  exact (m.inst 61 (by decide +kernel)).proof

def localLaws := conj (wallet 41) (conj (wallet 42) (wallet 44))
def bounds := conj (small 42) (conj (small 43) (conj (small 45) (small 46)))
def pieces := conj (piece 43 60 62) (conj (piece 45 60 63)
  (conj (piece 46 60 64) (piece 42 61 65)))
def observations := conj (inSquare 60) (conj descent (conj other pieces))
def input := conj observations (conj localLaws bounds)

def result := conj (Focus.source 41 46 64) (conj (Focus.source 44 45 63)
  (conj (tests 60 (Focus.source 42 43 62)) (conj (tests 60 (Focus.source 41 43 62))
    (tests 61 ((Focus.source 41 42 65).change 60 61)))))

def derive : Rule input result := by
  have h : Seq [input] input := Seq.top
  have z := h.first.first
  have a := h.first.second.first
  have b := h.first.second.second.first
  have p := h.first.second.second.second
  have u := h.second.first
  have d := h.second.second
  have l := (Seq.mp.liftTree built).mp (Seq.pair a (Seq.pair u.first.first
    (Seq.pair d.second.second.second p.second.second.first)))
  have r := (Seq.mp.liftTree right).mp (Seq.pair a (Seq.pair u.second.second.first
    (Seq.pair d.second.second.first p.second.first)))
  have c := Seq.pair d.second.first p.first
  have m := (Seq.mp.liftTree middle).mp (Seq.pair a (Seq.pair u.second.first.first c))
  have n := (Seq.mp.liftTree inner).mp (Seq.pair a (Seq.pair u.first.first c))
  have f : Seq [input] far :=
    Seq.pair b (Seq.pair u.first.first (Seq.pair d.first p.second.second.second))
  exact (Seq.pair (l.spec.spec.mp z) (Seq.pair (r.spec.spec.mp z)
    (Seq.pair m (Seq.pair n ((Seq.mp.liftTree outer).mp f))))).intro.proof

def layers := conj (Source.fits 60) (mem 62 61)
def closures := conj (tests 60 pairs) (tests 61 pairs)
def images := conj description (conj (value 62 66) (conj (value 64 67) (value 65 68)))
def stage := conj layers (conj closures images)
def start := conj input (conj stage Interchange.productsAt)

private def initial : Rule start Source.inputs := by
  have h : Seq [start] start := Seq.top
  have a := h.first.first.second.first
  have w := h.first.first.second.second
  have l := h.second.first.first
  have f : Seq [start] (imp (level 60) (Focus.sub 60 D)) :=
    a.second.first.inst 60 (by decide +kernel)
  have g : Seq [start] (imp (level 61) (Focus.sub 61 D)) :=
    a.second.first.inst 61 (by decide +kernel)
  have v := (Seq.mp.liftTree derive).mp h.first
  have y := h.first.second.first.second.first.second.second
  have k : Seq [start] (Source.window 42 43 62 46) :=
    Seq.pair (f.mp a.first) (Seq.pair h.second.second.second.second v.second.second.first)
  exact (Seq.pair k (Seq.pair w.second.second.second.first (Seq.pair w.second.second.second.second
    (Seq.pair (g.mp w.first.first) (Seq.pair l.second
      (Seq.pair l.first y)))))).intro.proof

private def left : Rule start CommonSquare.leftViews := by
  have h : Seq [start] start := Seq.top
  have a := h.first.first.second.first
  have w := h.first.first.second.second
  have l := h.second.first.second.first
  have i := h.second.first.second.second
  have v := (Seq.mp.liftTree derive).mp h.first
  have f : Seq [start] (imp (level 60) (Focus.sub 60 D)) :=
    a.second.first.inst 60 (by decide +kernel)
  have g : Seq [start] (imp (level 61) (Focus.sub 61 D)) :=
    a.second.first.inst 61 (by decide +kernel)
  have q := v.second.second.second
  have x := h.second.second
  have u : Seq [start] (TransferImage.view 43 62 45 66) :=
    Seq.pair (Seq.pair (f.mp a.first) (Seq.pair x.second.first q.first))
      (Seq.pair l.first (Seq.pair i.first i.second.first))
  have b : Seq [start] TransferImage.largeView :=
    Seq.pair (Seq.pair (g.mp w.first.first) (Seq.pair x.first q.second))
      (Seq.pair l.second (Seq.pair i.first i.second.second.second))
  have s : Seq [start] TransferImage.test := Seq.pair v.first
    (Seq.pair (l.first.spec.spec.mp h.first.first.first) (Seq.pair i.first i.second.second.first))
  exact (Seq.pair u (Seq.pair b s)).intro.proof

def moved := conj CommonSquare.rankData (conj CommonSquare.motion CommonSquare.elementaryAt)
def bridge : Rule (conj start moved) CommonSquare.data := by
  have h : Seq [conj start moved] (conj start moved) := Seq.top
  have v := (Seq.mp.liftTree derive).mp h.first.first
  have g := h.first.first.second.first.second.second.second.first
  have e : Seq [conj start moved]
      (imp (level 60) (TransferCell.admissible 60 D 44)) := g.inst 60 (by decide +kernel)
  have z := (e.mp h.first.first.first.second.first.first).second.second.second
  exact (Seq.pair ((Seq.mp.liftTree initial).mp h.first)
    (Seq.pair ((Seq.mp.liftTree left).mp h.first) (Seq.pair v.second.first (Seq.pair h.second.first (Seq.pair h.second.second z))))).intro.proof

end LTF.UG2.Window
