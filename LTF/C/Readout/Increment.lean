import LTF.C.Readout.Cells

/-! D02. The last label r maps to zero. On all earlier labels use
the successor cell on the same carrier, without choosing a new table. -/
namespace LTF.C.Hilbert.Readout.Increment
open Formula
open Table (cell inRange)
open Cells (fresh down)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

private def data := conj (succAt 1 70) (conj (down 1) (conj Coordinates.total FirstColumn.laws))
private def ctx := [succAt 120 126,zero,one,mem 120 70,data]
private def moves := all 70 (imp (mem 70 1) (all 72 (imp (succAt 70 72) (cell 70 124 72))))
private def reset := all 72 (imp (vacuous 72) (cell 1 124 72))

private def column : Seq ctx (conj moves reset) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak
  have w : Seq ctx (imp (FirstColumn.one 124) (conj moves reset)) :=
    h.second.second.second.inst 124 (by decide)
  have t : Seq ctx one := Seq.top.weak.weak
  have b : Seq ctx (ex 0 (conj (vacuous 0) (succAt 0 124))) := by
    apply Seq.raa _ t.weak
    apply Seq.gen 0 _ (fresh (by decide))
    apply Seq.intro
    exact Seq.deny (Seq.witness 0 (Seq.pair Seq.top.weak Seq.top)) Seq.top.weak.weak
  exact w.mp (Alpha.convert b (by decide))

private def internal : Seq ctx (imp (mem 126 70) (represents 120 124 126)) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak
  have k : Seq ctx (iff (mem 126 70) (inRange 126)) := h.first.inst 126 (by decide)
  have t := (Seq.mp.liftTree Cells.descend).mp h.second.first
  have b : Seq ctx (imp (inRange 126) (imp (succAt 120 126) (mem 120 1))) :=
    (t.inst 126 (by decide)).inst 120 (by decide)
  have m : Seq (mem 126 70::ctx) (mem 120 1) :=
    (b.weak.mp (k.first.weak.mp Seq.top)).mp Seq.top.weak
  have f : Seq ctx (imp (mem 120 1) (all 72 (imp (succAt 120 72) (cell 120 124 72)))) :=
    column.first.inst 120 (by decide)
  have c : Seq (mem 126 70::ctx) (cell 120 124 126) :=
    ((f.weak.mp m).inst 126 (by decide)).mp Seq.top.weak
  have z := (Seq.mp.liftTree Cells.representCell).mp h.second.second.first
  have u : Seq ctx (imp (cell 120 124 126) (represents 120 124 126)) :=
    (z.spec.inst 124 (by decide)).inst 126 (by decide)
  exact (u.weak.mp c).intro

private def endIndex : Seq ctx (imp (eq 126 70) (eq 120 1)) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak
  have s : Seq ctx (succAt 120 126) := Seq.top
  have t := Tree.generalize 16 (Tree.generalize 17 (Tree.generalize 63 Coordinates.predecessor))
  have b : Seq ctx (imp (succAt 120 70) (imp (succAt 1 70) (eq 120 1))) :=
    (((Seq.mp.liftTree t).inst 120 (by decide)).inst 1 (by decide)).inst 70 (by decide)
  have d : Seq (eq 126 70::ctx) (succAt 120 70) :=
    ((Seq.ax (.eqChange 126 70 (succAt 120 126) (by decide))).mp Seq.top).mp s.weak
  exact ((b.weak.mp d).mp h.first.weak).intro

private def endpoint : Seq ctx (imp (eq 126 70) (represents 120 124 125)) := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak
  have f : Seq ctx (imp zero (cell 1 124 125)) := column.second.inst 125 (by decide)
  have c := f.mp (Seq.top.weak : Seq ctx zero)
  have z := (Seq.mp.liftTree Cells.representCell).mp h.second.second.first
  have u : Seq ctx (imp (cell 120 124 125) (represents 120 124 125)) :=
    (z.spec.inst 124 (by decide)).inst 125 (by decide)
  have a : Seq (eq 126 70::ctx) (cell 120 124 125) := by
    apply Seq.raa c.weak.weak
    exact ((Seq.ax (.eqChange 120 1 (neg (cell 120 124 125)) (by decide))).mp
      (endIndex.weak.weak.mp Seq.top.weak)).mp Seq.top
  exact (u.weak.mp a).intro

private def supply : Rule data next := by
  have t : Seq [data] next := by
    apply Seq.gen 120 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 124 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 125 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 126 _ (fresh (by decide))
    exact (Seq.pair internal endpoint).intro
  exact t.intro.proof

def localRule : Rule Interval.ready next := by
  have h : Seq [Interval.ready] Interval.ready := Seq.top
  have x := (Seq.mp.liftTree Cells.closed).mp h.second.first
  have f := h.second.second
  have t : Seq [Interval.ready] data := Seq.pair h.first
    (Seq.pair x (Seq.pair f.first.first f.second.second.second.first))
  exact ((Seq.mp.liftTree supply).mp t).intro.proof

def derive : Rule sized next :=
  LTF.U1.cut Interval.atSize (LTF.U1.forgetOne 1 (by decide) localRule)

def tape : Checked (imp sized next) := compile derive

#check derive
#print axioms tape
end LTF.C.Hilbert.Readout.Increment
