import LTF.UG2.TransferImage
import LTF.UG2.Interchange

/-! G18 split and consumption

* G18a (600 lines, split above 1200). `Readings.ofLD` constructs the local
  commuting squares from the equality of the two actual products.
* G18b (260/520). `Interchange.fromComparison` discharges the identity case
  and joins membership, typing and uniqueness at the consumer.
* G18c (650/1300). `reduce` supplies the nonidentity comparison from two
  bounded transfers on a common family of witnesses.
* G18d (600/1200). `Agreement.fromMap` and `CommonLevel.universal` derive
  coherent local readings from agreement transfer and comparable levels.
* G18e (700/1400). `FiveValues.enough` supplies both levels, their four
  restrictions and the five simultaneous images. `RankGrowth.derive`
  proves expansion by set induction. `Representatives.readings` composes
  the result with restriction of the eligible graph.
* G18f (550/1100). `InternalTests.transfer` reduces the four transfers to
  their relativizations by transitivity, pairing and subset closure.
* G18g (420/840). `CodeLaws.get` projects grammar and truth clauses.
  `CodeRecord` produces each constructor and its four equations.
* G18h (520/1040). `CodeSyntax.construct` assembles a syntax witness
  shared by both Tarski relations.
* G18i (480/960). `Bindings.adequacy` identifies tuple evaluation with
  the relativized formula, using actual updates in both directions.
* G18j (450/900). `FixedFormula.transfer` uses one transported tuple.
  The four specializations yield `fixedTransfers` and `readingsFrom`.
* G18k (700/1400). `Alphabet.construct`, `Assignment.update` and
  `TupleTransport.transfer` supply the internal names and tuples.
* G18l (600/1200). `RegularMap`, `Envelope`, `Descending` and `Stable`
  supply the level and restricted map facts used by G18e and G18f.

Bounded transfer at a single representative. The same f in slot 73
is used for all five transported sets. The first test takes four parameters
and the second takes two. Neither refers to the multiplication table. -/
namespace LTF.UG2.CommonSquare
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D cell tests inSquare)
open Descent (edge I)
open Relation (fresh)
open TransferCell (reads preserves flip)
open Focus (sub)

set_option maxRecDepth 8192

def readEdges := conj (edge 73 60 69) (conj (edge 73 64 67)
  (conj (edge 73 65 68) (edge 73 62 66)))
def keepEdges := conj (edge 73 61 70) (edge 73 65 68)
def transfersTests := all 60 (all 64 (all 65 (all 62 (all 69 (all 67 (all 68 (all 66
  (imp readEdges (imp (reads 60 64 65 62) (reads 69 67 68 66))))))))))
def transfersAgreement := all 61 (all 65 (all 70 (all 68
  (imp keepEdges (imp (preserves 61 65) (preserves 70 68))))))
def elementaryAt := conj transfersTests transfersAgreement

def leftViews := conj (TransferImage.view 43 62 45 66)
  (conj TransferImage.largeView TransferImage.test)
def motion := conj (edge 73 60 69) (edge 73 61 70)
def rankData := conj (sub 60 69) (conj (sub 61 70)
  (conj (conj (mem 60 61) (sub 60 61)) (conj (mem 66 70) (mem 63 61))))
def data := conj Source.inputs (conj leftViews
  (conj (Focus.source 44 45 63) (conj rankData (conj (conj motion elementaryAt)
      (TransferCell.expands 60 44)))))

private def transfer : Rule data TransferCell.image := by
  have h : Seq [data] data := Seq.top
  have src := (Seq.mp.liftTree Source.derive).mp h.first
  have g := h.second.first
  have m := h.second.second.second.second.first
  have b : Seq [data] (edge 73 62 66) := g.first.second.second.second.second.first
  have t : Seq [data] (edge 73 65 68) := g.second.first.second.second.second.second.first
  have l : Seq [data] (edge 73 64 67) := g.second.second.second.second.second.second.first
  have p : Seq [data] readEdges :=
    Seq.pair m.first.first (Seq.pair l (Seq.pair t b))
  have q : Seq [data] keepEdges :=
    Seq.pair m.first.second t
  have r := m.second.first.spec.spec.spec.spec.spec.spec.spec.spec.mp p
  have k := m.second.second.spec.spec.spec.spec.mp q
  exact (Seq.pair (r.mp src.first) (k.mp src.second)).intro.proof

private def restrictRight : Rule (pieceAt 45 60 63) (piece 45 60 63) :=
  forgetOne 128 (by decide +kernel)
    (Seq.top (Γ := []) (p := conj (layer 128 60) (piece 45 60 63))).second.intro.proof

private def fit : Rule (conj (sub 61 70) (Source.fits 60)) (TransferCell.fits 60 70) := by
  let c := conj (sub 61 70) (Source.fits 60)
  let Γ := [Lift.ordered 79 15 16,inSquare 60,c]
  have h : Seq Γ c := Seq.top.weak.weak
  have j : Seq Γ (imp (mem 79 61) (mem 79 70)) := h.first.inst 79 (by decide +kernel)
  have g := j.mp ((h.second.spec.spec.mp Seq.top.weak).spec.mp Seq.top)
  have w := Seq.gen 79 g.intro (fresh (by decide +kernel))
  exact (Seq.gen 15 (Seq.gen 16 w.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

private def wider : Rule data (TransferCell.admissible 60 70 68) := by
  have h : Seq [data] data := Seq.top
  have r := h.second.second.second.first
  have a := r.second.second.first
  have k := r.second.first
  have s := (Seq.mp.liftTree TransferImage.large).mp h.second.first.second.first
  have b : Seq [data] (imp (mem 60 61) (mem 60 70)) := k.inst 60 (by decide +kernel)
  have d : Seq [data] (sub 60 70) := Seq.gen 84
    (Seq.intro (k.spec.weak.mp (a.second.spec.weak.mp Seq.top))) (fresh (by decide +kernel))
  have f := (Seq.mp.liftTree fit).mp
    (Seq.pair k h.first.second.second.second.second.second.first)
  have e : Seq [data] (TransferCell.expands 60 68) := by
    have q : Seq [data] (imp (conj (mem 60 61) (mem 87 61))
        (iff (edge 44 60 87) (edge 68 60 87))) :=
      (s.inst 60 (by decide +kernel)).inst 87 (by decide +kernel)
    have t : Seq [data] (imp (mem 87 60) (mem 87 61)) := a.second.inst 87 (by decide +kernel)
    have g := (q.weak.mp (Seq.pair a.first.weak (t.weak.mp Seq.top))).first
    have v := h.second.second.second.second.second
    exact Seq.gen 87 (Seq.intro (g.mp (v.spec.weak.mp Seq.top))) (fresh (by decide +kernel))
  exact (Seq.pair (b.mp a.first) (Seq.pair d (Seq.pair f e))).intro.proof

private def bounds : Rule data (conj (inSquare 69) TransferCell.scope) := by
  have h : Seq [data] data := Seq.top
  have r := h.second.second.second.first
  have a := h.second.second.first.second.first
  have u : Seq [data] (imp (mem 15 60) (mem 15 69)) := r.first.inst 15 (by decide +kernel)
  have v : Seq [data] (imp (mem 16 60) (mem 16 69)) := r.first.inst 16 (by decide +kernel)
  have k : Seq [data] (imp (mem 63 61) (mem 63 70)) := r.second.first.inst 63 (by decide +kernel)
  have b := r.second.second
  have d := Seq.pair (u.mp a.first) (v.mp a.second)
  exact (Seq.pair d (Seq.pair ((Seq.mp.liftTree wider).mp h)
    (Seq.pair b.second.first (k.mp b.second.second)))).intro.proof

private def conditions : Rule data TransferCell.conditions := by
  have h : Seq [data] data := Seq.top
  have u := h.second.first
  have r := h.second.second.first
  have a := r.second.first
  have e := (Seq.mp.liftTree bounds).mp h
  have x := (Seq.mp.liftTree TransferImage.small).mp u.first
  have y := (Seq.mp.liftTree TransferImage.large).mp u.second.first
  have f := h.first.second.second.second.second.second.first.spec.spec.mp a
  have b := h.second.second.second.first.second.second.second.second
  have v : Seq [data] TransferCell.view := Seq.pair b (Seq.pair f y)
  have m : Seq [data] (all 81 (imp (mem 81 60) (mem 81 D))) :=
    Alpha.convert h.first.first.first (by decide +kernel)
  have p : Seq [data] TransferCell.pieces :=
    Seq.pair ((Seq.mp.liftTree restrictRight).mp r.first) (Seq.pair m x)
  have g := (Seq.mp.liftTree transfer).mp h
  exact (Seq.pair a (Seq.pair e.first (Seq.pair v
    (Seq.pair p (Seq.pair e.second g))))).intro.proof

def result := iff (query 41 46) (query 44 45)
def compare : Rule data result := by
  have h : Seq [data] data := Seq.top
  have a := (Seq.mp.liftTree TransferImage.left).mp h.second.first.second.second
  have b := (Seq.mp.liftTree Focus.right).mp h.second.second.first
  have c := (Seq.mp.liftTree (LTF.U1.cut conditions TransferCell.compare)).mp h
  exact (TransferCell.chain (TransferCell.chain a c) (flip b)).intro.proof

def slots := [60,61,62,63,64,65,66,67,68,69,70,73]
def witnesses := tests D (Height.block slots data)
def demand := all 41 (all 42 (all 43 (imp Distribution.args (imp (neg (eq 41 I))
  (all 44 (all 45 (all 46 (imp Interchange.productsAt witnesses))))))))

private def close : Rule (Height.block slots data) result := by
  have h : Seq [data] result := ⟨compare⟩
  exact (Height.unpack slots h (by decide +kernel)).intro.proof

def pointwise : Rule witnesses Interchange.comparison :=
  underAll 15 (underAll 16 (underImp (inSquare D) close))

def reduce : Rule demand Interchange.nonidentity :=
  underAll 41 (underAll 42 (underAll 43 (underImp Distribution.args
    (underImp (neg (eq 41 I)) (underAll 44 (underAll 45
      (underAll 46 (underImp Interchange.productsAt pointwise))))))))

def readings (t : Rule ready Stage.total)
    (left : Rule ready (all 41 (imp (Stage.elt 41) (Stage.mul I 41 41))))
    (d : Rule ready demand) : Rule ready Distribution.readings :=
  Interchange.fromComparison t left (LTF.U1.cut d reduce)

end LTF.UG2.CommonSquare
