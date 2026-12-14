import LTF.C.Readout.Cells

/-! D03. Reuse all four output witnesses of Distrib.laws, in order.
The two descriptions of the last product share slot 126. -/
namespace LTF.C.Hilbert.Readout.Distributive
open Formula
open Table (inRange cell)
open Cells (fresh)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

private def data := conj (succAt 1 70) (conj Coordinates.total Distrib.laws)
private def args := [inside,data]
private def old := conj (cell 121 122 123) (conj (cell 120 121 124)
  (conj (cell 120 122 125) (conj (cell 120 123 126) (cell 124 125 126))))
private def tests := conj (mem 123 70) (conj (mem 124 70) (conj (mem 125 70) (conj (mem 126 70)
  (conj (represents 121 122 123) (conj (represents 120 121 124)
    (conj (represents 120 122 125) (conj (represents 120 123 126) (represents 124 125 126))))))))
private def outputs (p : Formula) := ex 123 (ex 124 (ex 125 (ex 126 p)))
private def ctx := old::ex 126 old::ex 125 (ex 126 old)::ex 124 (ex 125 (ex 126 old))::args

/-- Use three fresh binders before instantiating at b,c,x.
In particular b is not substituted under a binder for b. -/
private def slots : Rule Coordinates.total (all 117 (all 118 (all 119
    (imp (cell 117 118 119) (represents 117 118 119))))) := by
  have f : Seq [Coordinates.total] (all 120 (all 121 (all 122
      (imp (cell 120 121 122) (represents 120 121 122))))) :=
    (Seq.mp.liftTree Cells.representCell).mp Seq.top
  have p : Seq [Coordinates.total] (imp (cell 117 118 119) (represents 117 118 119)) :=
    ((f.inst 117 (by decide)).inst 118 (by decide)).inst 119 (by decide)
  have u := Seq.gen 119 p (fresh (by decide))
  exact (Seq.gen 117 (Seq.gen 118 u (fresh (by decide))) (fresh (by decide))).intro.proof

private def products : Seq ctx tests := by
  have h : Seq ctx data := Seq.top.weak.weak.weak.weak.weak
  have c : Seq ctx old := Seq.top
  have f := (Seq.mp.liftTree slots).mp h.second.first
  have x : Seq ctx (imp (cell 121 122 123) (represents 121 122 123)) :=
    ((f.inst 121 (by decide)).inst 122 (by decide)).inst 123 (by decide)
  have y : Seq ctx (imp (cell 120 121 124) (represents 120 121 124)) :=
    ((f.inst 120 (by decide)).inst 121 (by decide)).inst 124 (by decide)
  have z : Seq ctx (imp (cell 120 122 125) (represents 120 122 125)) :=
    ((f.inst 120 (by decide)).inst 122 (by decide)).inst 125 (by decide)
  have w : Seq ctx (imp (cell 120 123 126) (represents 120 123 126)) :=
    ((f.inst 120 (by decide)).inst 123 (by decide)).inst 126 (by decide)
  have v : Seq ctx (imp (cell 124 125 126) (represents 124 125 126)) :=
    ((f.inst 124 (by decide)).inst 125 (by decide)).inst 126 (by decide)
  have mx : Seq ctx (iff (mem 123 70) (inRange 123)) := h.first.inst 123 (by decide)
  have my : Seq ctx (iff (mem 124 70) (inRange 124)) := h.first.inst 124 (by decide)
  have mz : Seq ctx (iff (mem 125 70) (inRange 125)) := h.first.inst 125 (by decide)
  have mw : Seq ctx (iff (mem 126 70) (inRange 126)) := h.first.inst 126 (by decide)
  have e := c.second.second.second
  have p := Seq.pair (x.mp c.first) (Seq.pair (y.mp c.second.first)
    (Seq.pair (z.mp c.second.second.first) (Seq.pair (w.mp e.first) (v.mp e.second))))
  exact Seq.pair (mx.second.mp c.first.second.first)
    (Seq.pair (my.second.mp c.second.first.second.first)
      (Seq.pair (mz.second.mp c.second.second.first.second.first)
        (Seq.pair (mw.second.mp e.first.second.first) p)))

set_option maxRecDepth 8192 in
private def obtainCells : Seq args (outputs old) := by
  have h : Seq args data := Seq.top.weak
  have a : Seq args inside := Seq.top
  have x : Seq args (iff (mem 120 70) (inRange 120)) := h.first.inst 120 (by decide)
  have y : Seq args (iff (mem 121 70) (inRange 121)) := h.first.inst 121 (by decide)
  have z : Seq args (iff (mem 122 70) (inRange 122)) := h.first.inst 122 (by decide)
  have k := Seq.pair (x.first.mp a.first.first)
    (Seq.pair (y.first.mp a.first.second) (z.first.mp a.second))
  have w := ((h.second.second.inst 120 (by decide)).inst 121 (by decide)).inst 122 (by decide)
  exact Alpha.convert (w.mp k) (by decide)

private def supply : Rule data ld := by
  have p : Seq args (outputs tests) := by
    apply Seq.obtainEx obtainCells _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.witness 123 (Seq.witness 124 (Seq.witness 125 (Seq.witness 126 products)))
  have u := Seq.gen 122 p.intro (fresh (by decide))
  exact (Seq.gen 120 (Seq.gen 121 u (fresh (by decide))) (fresh (by decide))).intro.proof

def localRule : Rule Interval.ready ld := by
  have h : Seq [Interval.ready] Interval.ready := Seq.top
  have f := h.second.second
  have t : Seq [Interval.ready] data :=
    Seq.pair h.first (Seq.pair f.first.first f.second.second.second.second)
  exact ((Seq.mp.liftTree supply).mp t).intro.proof

def derive : Rule sized ld :=
  LTF.U1.cut Interval.atSize (LTF.U1.forgetOne 1 (by decide) localRule)

def tape : Checked (imp sized ld) := compile derive

#check derive
#print axioms tape
end LTF.C.Hilbert.Readout.Distributive
