import LTF.C.Readout.Cells

/-! D01. Transport existence along a coordinate label and uniqueness
backwards along *every* proposed output representative. -/
namespace LTF.C.Hilbert.Readout.Totality
open Formula
open Table (cell inRange inputs)
open Cells (fresh down)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

private def data := conj (succAt 1 70) (conj (down 1) (conj Coordinates.laws Table.laws))
private def pair := inputs 120 121
private def witness := conj (inRange 122) (cell 120 121 122)
private def ctx := [witness,pair,data]
private def competing := [represents 120 121 123,mem 123 70,witness,pair,data]

private def reverse : Seq competing (cell 120 121 123) := by
  have h : Seq competing data := Seq.top.weak.weak.weak.weak
  have p : Seq competing pair := Seq.top.weak.weak.weak
  have b : Seq competing (iff (mem 123 70) (inRange 123)) :=
    h.first.inst 123 (by decide)
  have t : Seq competing (imp
      (conj (down 1) (conj Coordinates.single (conj pair (inRange 123))))
      (imp (represents 120 121 123) (cell 120 121 123))) :=
    (Seq.mp.liftTree (Tree.generalize 122 Cells.reverse)).inst 123 (by decide)
  have k := Seq.pair h.second.first
    (Seq.pair h.second.second.first.second.second.first (Seq.pair p (b.first.mp Seq.top.weak)))
  exact (t.mp k).mp Seq.top

private def unique : Seq ctx (all 123 (imp (mem 123 70)
    (imp (represents 120 121 123) (eq 122 123)))) := by
  have w : Seq competing witness := Seq.top.weak.weak
  have h : Seq competing data := Seq.top.weak.weak.weak.weak
  have u : Seq competing (imp (cell 120 121 122) (imp (cell 120 121 123) (eq 122 123))) :=
    (((h.second.second.second.second.inst 120 (by decide)).inst 121 (by decide)).inst
      122 (by decide)).inst 123 (by decide)
  exact Seq.gen 123 ((u.mp w.second).mp reverse).intro.intro (fresh (by decide))

private def output := conj (mem 122 70) (conj (represents 120 121 122)
  (all 123 (imp (mem 123 70) (imp (represents 120 121 123) (eq 122 123)))))

private def choose : Seq [pair,data] (ex 122 output) := by
  have h : Seq [pair,data] data := Seq.top.weak
  have t : Seq [pair,data] (imp pair (ex 72 (conj (inRange 72) (cell 120 121 72)))) :=
    (h.second.second.second.first.inst 120 (by decide)).inst 121 (by decide)
  have k : Seq [pair,data] (ex 122 witness) := Alpha.convert (t.mp Seq.top) (by decide)
  have c : Seq ctx witness := Seq.top
  have m : Seq ctx (iff (mem 122 70) (inRange 122)) := h.weak.first.inst 122 (by decide)
  have f := (Seq.mp.liftTree Cells.representCell).mp (h.weak (q := witness)).second.second.first.first
  have r : Seq ctx output := Seq.pair (m.second.mp c.first)
    (Seq.pair (f.spec.spec.spec.mp c.second) unique)
  exact Seq.obtainEx k (Seq.witness 122 r) (fresh (by decide)) (by decide)

private def supply : Rule data total := by
  let Γ := [rowCol,data]
  have h : Seq Γ data := Seq.top.weak
  have a : Seq Γ rowCol := Seq.top
  have r : Seq Γ (iff (mem 120 70) (inRange 120)) := h.first.inst 120 (by decide)
  have s : Seq Γ (iff (mem 121 70) (inRange 121)) := h.first.inst 121 (by decide)
  have p : Seq Γ pair := Seq.pair (r.first.mp a.first) (s.first.mp a.second)
  have w := Seq.gen 121 (choose.intro.weak.mp p).intro (fresh (by decide))
  exact (Seq.gen 120 w (fresh (by decide))).intro.proof

def localRule : Rule Interval.ready total := by
  have h : Seq [Interval.ready] Interval.ready := Seq.top
  have x := (Seq.mp.liftTree Cells.closed).mp h.second.first
  have f := h.second.second
  have t : Seq [Interval.ready] data :=
    Seq.pair h.first (Seq.pair x (Seq.pair f.first f.second.second.first))
  exact ((Seq.mp.liftTree supply).mp t).intro.proof

def derive : Rule sized total :=
  LTF.U1.cut Interval.atSize (LTF.U1.forgetOne 1 (by decide) localRule)

def tape : Checked (imp sized total) := compile derive

#check derive
#print axioms tape
end LTF.C.Hilbert.Readout.Totality
