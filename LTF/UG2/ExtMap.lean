import LTF.UG2.ExtBounds

/-! The extended graph agrees on every old input and has exactly
one value at gamma. The quantified output is unrestricted. -/
namespace LTF.UG2.Extension
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (agrees)
open LTF.U1.Junk (clearSlots)
open RankRule (sub)
open Descent (edge)
set_option maxRecDepth 8192

def rangeOf (j : Nat) := all 37 (all 38 (imp (edge j 37 38) (mem 38 91)))
def terminal (f : Nat) := conj (edge f 27 90) (all 109 (imp (edge f 27 109) (eq 109 90)))
def extended (f j : Nat) := conj (mem f 84) (conj (agrees f j) (terminal f))
private def context := conj bounds (conj tower graph)
private def full := conj context (rangeOf 66)

private def includes : Rule context (sub 91 60) := by
  have d : Seq [context] context := Seq.top
  have t := d.first.second.second.second.second.first
  have u : Seq [context] (imp (mem 40 91) (sub 40 91)) := Alpha.convert t.spec (by decide)
  have v : Seq [context] (iff (mem 40 60) (sub 40 91)) :=
    d.second.first.first.second.inst 40 (by decide)
  have w := Seq.gen 40 (Seq.intro (v.second.weak.mp (u.weak.mp Seq.top))) (clearSlots (by decide))
  exact (Alpha.convert w (q := sub 91 60) (by decide)).intro.proof

private def same : Rule full (agrees 63 66) := by
  let Γ := [mem 37 30,full]
  have h : Seq Γ full := Seq.top.weak
  have g := h.first.second.second
  have f := (Seq.mp.liftTree read).mp g
  have k := (Seq.mp.liftTree hold).mp h.first.second.first
  have b := (Seq.mp.liftTree write).mp (Seq.pair g k)
  have u : Seq Γ (imp (mem 37 30) (mem 37 91)) := h.first.first.second.first.inst 37 (by decide)
  have inc := (Seq.mp.liftTree includes).mp h.first
  have l : Seq Γ (imp (mem 37 91) (mem 37 60)) := inc.inst 37 (by decide)
  have r : Seq Γ (imp (mem 38 91) (mem 38 60)) := inc.inst 38 (by decide)
  have n : Seq Γ (neg (eq 37 27)) := by
    have m : Seq Γ (mem 37 30) := Seq.top
    have e : Seq (eq 37 27::Γ) (eq 37 27) := Seq.top
    have z : Seq (eq 37 27::Γ) (mem 27 30) := eqMove e m.weak rfl
    exact Seq.deny z h.first.first.first.weak
  have y : Seq Γ (iff (edge 63 37 38) (edge 66 37 38)) := by
    apply Seq.pair
    · exact Seq.intro ((f.spec.spec.weak.mp Seq.top).first.mp Seq.top.weak)
    · apply Seq.intro
      let Δ := edge 66 37 38::Γ
      have a : Seq Δ (edge 66 37 38) := Seq.top
      have d := r.weak.mp (h.second.spec.spec.weak.mp a)
      have test : Seq Δ (specAt 37 38) := Seq.pair (Seq.intro a.weak)
        (Seq.intro (Seq.boom Seq.top n.weak.weak))
      exact (b.spec.spec.weak.mp (Seq.pair (l.mp (u.mp Seq.top)).weak d)).mp test
  have z := Seq.gen 37 (Seq.gen 38 y (clearSlots (by decide))).intro
    (clearSlots (by decide))
  exact (align z (q := agrees 63 66) (by decide)).intro.proof

private def endValue : Rule context (terminal 63) := by
  have h : Seq [context] context := Seq.top
  have i : Seq [context] (imp (mem 27 91) (mem 27 60)) :=
    ((Seq.mp.liftTree includes).mp h).inst 27 (by decide)
  have j : Seq [context] (iff (mem 90 60) (sub 90 91)) :=
    h.second.first.first.second.inst 90 (by decide)
  have a := i.mp h.first.second.second.first
  have b := j.second.mp h.first.second.second.second.first
  have k := (Seq.mp.liftTree hold).mp h.second.first
  have w := (Seq.mp.liftTree write).mp (Seq.pair h.second.second k)
  have v : Seq [context] (imp (conj (mem 27 60) (mem 90 60))
      (imp (specAt 27 90) (edge 63 27 90))) := (w.inst 27 (by decide)).inst 90 (by decide)
  have d : Seq [context] (specAt 27 90) :=
    Seq.pair (Seq.intro (Seq.boom Seq.top h.first.first.weak)) (Seq.intro (Seq.ax (.refl 90)))
  have q := (Seq.mp.liftTree read).mp h.second.second
  have m : Seq [context] (imp (edge 63 27 109) (specAt 27 109)) :=
    (q.inst 27 (by decide)).inst 109 (by decide)
  have u := Seq.gen 109 (Seq.intro ((m.weak.mp Seq.top).second.mp (Seq.ax (.refl 27))))
    (clearSlots (by decide))
  exact (Seq.pair ((v.mp (Seq.pair a b)).mp d) u).intro.proof

private def build : Rule full (extended 63 66) := by
  have h : Seq [full] full := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree small).mp h.first) (Seq.pair
    ((Seq.mp.liftTree same).mp h) ((Seq.mp.liftTree endValue).mp h.first))).intro.proof

def extendMap : Rule (conj bounds (rangeOf 66)) (ex 63 (extended 63 66)) := by
  let p := conj bounds (rangeOf 66)
  have h : Seq [p] p := Seq.top
  have a : Seq [tower,p] (ex 63 (extended 63 66)) := by
    apply Seq.obtainEx (Seq.mp.liftTree separate) _ (clearSlots (by decide)) (by decide)
    have c : Seq [graph,tower,p] context := Seq.pair h.first.weak.weak (Seq.pair Seq.top.weak Seq.top)
    exact Seq.witness 63 ((Seq.mp.liftTree build).mp (Seq.pair c h.second.weak.weak))
  have t := (Seq.mp.liftTree climb).mp h.first
  have v : Seq [Height.block [60,61,62] tower,p] (ex 63 (extended 63 66)) :=
    Height.unpack [60,61,62] a (by decide)
  exact (v.intro.mp t).intro.proof

end LTF.UG2.Extension
