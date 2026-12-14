import LTF.UG2.Aperture

/-! Associate the same representative to all five sets chosen at a
test. The two levels need only increase, while the three other images
are read through their graph entries. -/
namespace LTF.UG2.FiveValues
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D tests inSquare block)
open Agreement (level mapData)
open Relation (fresh)
open Focus (sub)
open TransferImage (pairs value)
open Descent (edge)
open Stage (elt)
open Aperture (selectedSets choice)

set_option maxRecDepth 8192

def members := all 62 (all 61 (all 66 (all 70
  (imp (edge 73 62 66) (imp (edge 73 61 70) (imp (mem 62 61) (mem 66 70)))))))
def info := conj mapData (conj members CommonSquare.elementaryAt)
def supply := all 41 (imp (elt 41) (ex 73 info))
def lower := conj (edge 73 60 69) (sub 60 69)
def upper := conj (edge 73 61 70) (sub 61 70)
def arguments := conj selectedSets info
def levels := conj (ex 69 lower) (conj (ex 70 upper)
  (conj Window.closures (mem 61 D)))

private def levelsAt (x : Fin 140) := imp (level x) (conj (mem x D)
  (conj (sub x D) (conj (tests x pairs)
    (ex 84 (conj (edge 73 x 84) (all 87 (imp (mem 87 x) (mem 87 84))))))))

private def choose : Rule arguments levels := by
  have h : Seq [arguments] arguments := Seq.top
  have s := h.second.first.second.second
  have m : Seq [arguments] (levelsAt 60) := s.inst 60 (by decide +kernel)
  have n : Seq [arguments] (levelsAt 61) := s.inst 61 (by decide +kernel)
  have a := m.mp h.first.first.second.first.first
  have b := n.mp h.first.first.second.second.first.first
  have d : Seq [arguments] (ex 69 lower) := Alpha.convert a.second.second.second (by decide +kernel)
  have e : Seq [arguments] (ex 70 upper) := Alpha.convert b.second.second.second (by decide +kernel)
  exact (Seq.pair d (Seq.pair e (Seq.pair (Seq.pair a.second.second.first
    b.second.second.first) b.first))).intro.proof

private def list := [66,67,68,69,70]
private def values := conj (value 62 66) (conj (value 64 67)
  (conj (value 65 68) (conj lower upper)))
private def pick : Rule arguments (block list values) := by
  have h : Seq [arguments] arguments := Seq.top
  have c := (Seq.mp.liftTree choose).mp h
  have s := h.second.first.first
  have m : Seq [arguments] (imp (mem 62 D) (ex 85 (value 62 85))) := s.inst 62 (by decide +kernel)
  have n : Seq [arguments] (imp (mem 64 D) (ex 85 (value 64 85))) := s.inst 64 (by decide +kernel)
  have k : Seq [arguments] (imp (mem 65 D) (ex 85 (value 65 85))) := s.inst 65 (by decide +kernel)
  have u : Seq [arguments] (levelsAt 61) := h.second.first.second.second.inst 61 (by decide +kernel)
  have t := (u.mp h.first.first.second.second.first.first).second.first
  have w : Seq [arguments] (imp (mem 62 61) (mem 62 D)) := t.inst 62 (by decide +kernel)
  have z := h.first.second.second.second
  have a : Seq [arguments] (ex 66 (value 62 66)) := Alpha.convert (m.mp (w.mp z.first)) (by decide +kernel)
  have b : Seq [arguments] (ex 67 (value 64 67)) := Alpha.convert (n.mp z.second.second.first) (by decide +kernel)
  have e : Seq [arguments] (ex 68 (value 65 68)) := Alpha.convert (k.mp z.second.second.second) (by decide +kernel)
  have d : Seq [arguments] (block list values) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx e.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx c.first.weak.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx c.second.first.weak.weak.weak.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 66 (Seq.witness 67 (Seq.witness 68 (Seq.witness 69 (Seq.witness 70
      (Seq.pair Seq.top.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak
        (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))))))
  exact d.intro.proof

private def setup : Rule (conj values arguments) Geometric.witness := by
  let p := conj values arguments
  have h : Seq [p] p := Seq.top
  have a := h.second.first
  have i := h.second.second
  have t := h.first
  have b := a.second.second.second
  have l := t.second.second.second
  have m := ((i.second.first.spec.spec.spec.spec.mp t.first.second.first).mp l.second.first).mp b.first
  have r : Seq [p] CommonSquare.rankData := Seq.pair l.first.second (Seq.pair l.second.second
    (Seq.pair a.second.first (Seq.pair m b.second.first)))
  have y : Seq [p] Window.moved := Seq.pair r
    (Seq.pair (Seq.pair l.first.first l.second.first) i.second.second)
  have d := (Seq.mp.liftTree choose).mp h.second
  have g : Seq [p] Window.images := Seq.pair i.first.second.first.second
    (Seq.pair t.first (Seq.pair t.second.first t.second.second.first))
  have j : Seq [p] Window.stage := Seq.pair (Seq.pair a.second.second.first b.first)
    (Seq.pair d.second.second.first g)
  exact (Seq.pair a.first (Seq.pair j y)).intro.proof

private def result := block CommonSquare.slots Geometric.witness
private def close : Rule arguments result := by
  have h : Seq [values,arguments] arguments := Seq.top.weak
  have w := (Seq.mp.liftTree setup).mp (Seq.pair Seq.top h)
  have k := Height.unpack list (Geometric.packSlots w CommonSquare.slots) (by decide +kernel)
  exact (k.intro.mp ((Seq.mp.liftTree pick).mp Seq.top)).intro.proof

private def join : Rule (conj choice (ex 73 info)) result := by
  let p := conj choice (ex 73 info)
  have h : Seq [p] p := Seq.top
  have d : Seq [p] result := by
    apply Seq.obtainEx h.second _ (fresh (by decide +kernel)) (by decide +kernel)
    have a : Seq [selectedSets,info,p] info := Seq.top.weak
    have b := (Seq.mp.liftTree close).mp (Seq.pair Seq.top a)
    exact (Height.unpack Aperture.slots b (by decide +kernel)).intro.mp h.first.weak
  exact d.intro.proof

def family : Rule (conj layered supply) Geometric.family := by
  let p := conj layered supply
  have h : Seq [inSquare D,elt 41,p] p := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree Aperture.build).mp h.first).spec.spec.mp Seq.top
  have b := h.second.spec.mp Seq.top.weak
  have d := (Seq.mp.liftTree join).mp (Seq.pair a b)
  have z := Seq.gen 15 (Seq.gen 16 d.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have u := Seq.gen 45 (Seq.gen 46 z (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have v := Seq.gen 42 (Seq.gen 43 u (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 41 v.intro (fresh (by decide +kernel))).intro.proof

def enough : Rule (conj layered supply) Geometric.input := by
  have h : Seq [conj layered supply] (conj layered supply) := Seq.top
  have k : Rule supply Geometric.localMaps :=
    underAll 41 (underImp (elt 41) (Stage.liftEx 73 project))
  exact (Seq.pair ((Seq.mp.liftTree k).mp h.second)
    ((Seq.mp.liftTree family).mp h)).intro.proof

end LTF.UG2.FiveValues
