import LTF.UG3.Rectangle
import LTF.UG3.Common
import LTF.UG3.Pool
import LTF.UG3.Big

/-! Composition of the two transport directions. The old lookup and
the larger transferred piece use the same column, by the coordinate
law in samePiece. All residual transfer requirements are formulas. -/
namespace LTF.UG3.Rectangle
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (D F B inSquare cell)
open Descent (edge)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def transportAt (s t v x y w : Nat) :=
  imp (conj (mem s D) (conj (mem t D) (mem v D)))
    (imp (conj (edge F s x) (conj (edge F t y) (edge F v w)))
      (imp (condition s t v) (condition x y w)))

def transport := all 64 (all 65 (all 66 (all 67 (all 68 (all 69
  (transportAt 64 65 66 67 68 69))))))

def expands := all 128 (all 121 (all 120 (imp (layer 128 121) (imp (edge F 121 120)
  (all 15 (imp (mem 15 121) (mem 15 120)))))))

def original := conj (Stage.elt 115) (conj (coords 115)
  (conj (layer 116 117) (conj (piece 115 117 118)
    (conj (edge F 116 Height.i) (edge F 118 B)))))

def large := all 115 (all 116 (all 117 (all 118 (all 119
  (imp original (imp (edge F 117 119) Big.tests))))))

def transferData := conj transport (conj expands large)

private def sources := conj (piece 115 117 118) (piece 115 121 17)
private def inputs := conj (mem 118 D) (conj (mem 17 D) (conj (mem 117 D) (mem 121 D)))
private def images := conj (edge F 118 B) (conj (edge F 17 18)
  (conj (edge F 117 119) (edge F 121 120)))
private def covers := conj (inSquare 119) (inSquare 120)
private def answer := iff (cell B) (cell 18)

private def compare : Rule transport (imp sources (imp inputs (imp images (imp covers answer)))) := by
  let Γ := [covers,images,inputs,sources,transport]
  have c : Seq Γ covers := Seq.top
  have f : Seq Γ images := Seq.top.weak
  have d : Seq Γ inputs := Seq.top.weak.weak
  have p : Seq Γ sources := Seq.top.weak.weak.weak
  have t : Seq Γ transport := Seq.top.weak.weak.weak.weak
  have l : Seq Γ (transportAt 118 17 121 B 18 120) :=
    (((((t.inst 118 (by decide)).inst 17 (by decide)).inst 121 (by decide)).inst B
      (by decide)).inst 18 (by decide)).inst 120 (by decide)
  have r : Seq Γ (transportAt 17 118 117 18 B 119) :=
    (((((t.inst 17 (by decide)).inst 118 (by decide)).inst 117 (by decide)).inst 18
      (by decide)).inst B (by decide)).inst 119 (by decide)
  have a : Seq Γ (imp (piece 115 117 118) (imp (piece 115 121 17) (condition 118 17 121))) :=
    ((((Seq.mp.liftTree sourceRule).inst 117 (by decide)).inst 118 (by decide)).inst 121
      (by decide)).inst 17 (by decide)
  have b : Seq Γ (imp (piece 115 121 17) (imp (piece 115 117 118) (condition 17 118 117))) :=
    ((((Seq.mp.liftTree sourceRule).inst 121 (by decide)).inst 17 (by decide)).inst 117
      (by decide)).inst 118 (by decide)
  have u := l.mp (Seq.pair d.first (Seq.pair d.second.first d.second.second.second))
  have v := r.mp (Seq.pair d.second.first (Seq.pair d.first d.second.second.first))
  have x := (u.mp (Seq.pair f.first (Seq.pair f.second.first f.second.second.second))).mp
    ((a.mp p.first).mp p.second)
  have y := (v.mp (Seq.pair f.second.first (Seq.pair f.first f.second.second.first))).mp
    ((b.mp p.second).mp p.first)
  have m : Seq Γ (imp (condition B 18 120) (imp (inSquare 120) (imp (cell B) (cell 18)))) :=
    (((Seq.mp.liftTree targetRule).inst B (by decide)).inst 18 (by decide)).inst 120 (by decide)
  have n : Seq Γ (imp (condition 18 B 119) (imp (inSquare 119) (imp (cell 18) (cell B)))) :=
    (((Seq.mp.liftTree targetRule).inst 18 (by decide)).inst B (by decide)).inst 119 (by decide)
  exact (Seq.pair ((m.mp x).mp c.second) ((n.mp y).mp c.first)).intro.intro.intro.intro.intro.proof

private def short := conj (layer 128 121) (piece 115 121 17)
private def inside : Rule layered (imp original (imp short inputs)) := by
  let Γ := [short,original,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have o : Seq Γ original := Seq.top.weak
  have a : Seq Γ short := Seq.top
  have r := (Seq.mp.liftTree Square.layerFacts).mp h
  have k := (Seq.mp.liftTree Square.pieceMem).mp h
  have j : Seq Γ (imp (layer 116 117) (conj (mem 117 D) (Endpoint.trans 117))) :=
    (r.inst 116 (by decide)).inst 117 (by decide)
  have x : Seq Γ (imp (pieceAt 115 117 118) (mem 118 D)) :=
    (k.spec.inst 117 (by decide)).inst 118 (by decide)
  have y : Seq Γ (imp (pieceAt 115 121 17) (mem 17 D)) :=
    k.spec.spec.inst 17 (by decide)
  have b : Seq Γ (pieceAt 115 117 118) := by
    let n := all 128 (neg (conj (layer 128 117) (piece 115 117 118)))
    have t : Seq (n::Γ) n := Seq.top
    exact Seq.deny (Seq.pair o.second.second.first o.second.second.second.first).weak
      (t.inst 116 (by decide))
  have z := Seq.pair (j.mp o.second.second.first).first (r.spec.spec.mp a.first).first
  exact (Seq.pair (x.mp b) (Seq.pair (y.mp (Seq.witness 128 a)) z)).intro.intro.intro.proof

private def frameData := conj layered (conj poolLaw lifted)
private def window := conj (inSquare D) (inSquare 121)
private def destinations := conj (edge F 117 119) (edge F 121 120)
private def bothImages : Rule frameData (imp transferData (imp original
    (imp short (imp window (imp destinations covers))))) := by
  let Γ := [destinations,window,short,original,transferData,frameData]
  have d : Seq Γ destinations := Seq.top
  have q : Seq Γ window := Seq.top.weak
  have s : Seq Γ short := Seq.top.weak.weak
  have o : Seq Γ original := Seq.top.weak.weak.weak
  have t : Seq Γ transferData := Seq.top.weak.weak.weak.weak
  have f : Seq Γ frameData := Seq.top.weak.weak.weak.weak.weak
  have a := (t.second.second.spec.spec.spec.spec.spec.mp o).mp d.first
  have z := (Seq.mp.liftTree Big.cover).mp (Seq.pair f.first (Seq.pair f.second.first
    (Seq.pair f.second.second (Seq.pair o.second.second.second.first a))))
  have b := (t.second.first.spec.spec.spec.mp s.first).mp d.second
  have l : Seq Γ (imp (mem 16 D) (mem 16 119)) := z.inst 16 (by decide)
  have r : Seq Γ (imp (mem 16 121) (mem 16 120)) := b.inst 16 (by decide)
  have x := Seq.pair (z.spec.mp q.first.first) (l.mp q.first.second)
  have y := Seq.pair (b.spec.mp q.second.first) (r.mp q.second.second)
  exact (Seq.pair x y).intro.intro.intro.intro.intro.intro.proof

private def useImages : Rule frameData (imp transferData (imp Square.onDomain
    (imp original (imp short (imp window (imp (edge F 17 18) answer)))))) := by
  let Γ := [edge F 17 18,window,short,original,Square.onDomain,transferData,frameData]
  have e : Seq Γ (edge F 17 18) := Seq.top
  have q : Seq Γ window := Seq.top.weak
  have s : Seq Γ short := Seq.top.weak.weak
  have o : Seq Γ original := Seq.top.weak.weak.weak
  have m : Seq Γ Square.onDomain := Seq.top.weak.weak.weak.weak
  have t : Seq Γ transferData := Seq.top.weak.weak.weak.weak.weak
  have f : Seq Γ frameData := Seq.top.weak.weak.weak.weak.weak.weak
  have a := (((Seq.mp.liftTree inside).mp f.first).mp o).mp s
  have l : Seq Γ (imp (mem 117 D) (ex 123 (edge F 117 123))) := m.inst 117 (by decide)
  have r : Seq Γ (imp (mem 121 D) (ex 123 (edge F 121 123))) := m.inst 121 (by decide)
  have x : Seq Γ (ex 119 (edge F 117 119)) := Alpha.convert (l.mp a.second.second.first) (by decide)
  have y : Seq Γ (ex 120 (edge F 121 120)) := Alpha.convert (r.mp a.second.second.second) (by decide)
  have b := (((((Seq.mp.liftTree bothImages).mp f).mp t).mp o).mp s).mp q
  have j := (((Seq.mp.liftTree compare).mp t.first).mp (Seq.pair o.second.second.second.first
    s.second)).mp a
  have u : Seq Γ answer := by
    apply Seq.obtainEx x _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx y.weak _ (fresh (by decide)) (by decide)
    let Δ := edge F 121 120 :: edge F 117 119 :: Γ
    have v : Seq Δ destinations := Seq.pair Seq.top.weak Seq.top
    have w : Seq Δ images :=
      Seq.pair o.second.second.second.second.second.weak.weak (Seq.pair e.weak.weak v)
    exact (j.weak.weak.mp w).mp (b.weak.weak.mp v)
  exact u.intro.intro.intro.intro.intro.intro.intro.proof

private def localRule : Rule frameData (imp transferData (imp Square.onDomain
    (imp original Height.compatible))) := by
  let Γ := [Height.available,inSquare D,original,Square.onDomain,transferData,frameData]
  have e : Seq Γ Height.available := Seq.top
  have q : Seq Γ (inSquare D) := Seq.top.weak
  have o : Seq Γ original := Seq.top.weak.weak
  have m : Seq Γ Square.onDomain := Seq.top.weak.weak.weak
  have t : Seq Γ transferData := Seq.top.weak.weak.weak.weak
  have f : Seq Γ frameData := Seq.top.weak.weak.weak.weak.weak
  have j := (Seq.mp.liftTree Square.joint).mp f.first
  let c := conj (pieceAt 115 121 17) (inSquare 121)
  have h : Seq Γ (ex 121 c) := (j.spec.mp o.second.first).spec.spec.spec.mp e.first
  have b := ((((Seq.mp.liftTree useImages).mp f).mp t).mp m).mp o
  have w : Seq Γ answer := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have a : Seq (c::Γ) c := Seq.top
    apply Seq.obtainEx a.first _ (fresh (by decide)) (by decide)
    exact ((b.weak.weak.mp Seq.top).mp (Seq.pair q.weak.weak a.second.weak)).mp e.second.weak.weak
  have x := Seq.gen 17 (Seq.gen 18 w.intro (fresh (by decide))) (fresh (by decide))
  have y := Seq.gen 15 (Seq.gen 16 x.intro (fresh (by decide))) (fresh (by decide))
  exact y.intro.intro.intro.intro.proof

private def consume : Rule frameData (imp transferData (imp Square.onDomain
    (imp samePiece Height.compatible))) := by
  let Γ := [original,Square.onDomain,transferData,frameData]
  have v : Seq Γ Height.compatible :=
    ((((Seq.mp.liftTree localRule).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak).mp
      Seq.top.weak).mp Seq.top
  exact (Height.unpack [115,116,117,118] v (by decide)).intro.intro.intro.intro.proof

/-- G26 after separating the bounded transfer formulas. -/
def afterTransfer : Rule interpolationBody (imp transferData Height.compatible) := by
  let Γ := [transferData,interpolationBody]
  have h : Seq Γ interpolationBody := Seq.top.weak
  have c : Seq Γ carrierData := h.first.first.first.first
  have l : Seq Γ layered := c.first.first.first.first
  have z := h.second.second.second.second
  have f : Seq Γ frameData := Seq.pair l (Seq.pair c.first.second z.first)
  have m := (Seq.mp.liftTree Square.totalF).mp (Seq.pair c.first.second h.second.second.first.first)
  exact (((((Seq.mp.liftTree consume).mp f).mp Seq.top).mp m).mp z.second).intro.intro.proof

end LTF.UG3.Rectangle
