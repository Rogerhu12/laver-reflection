import LTF.UG1.AbsoluteMaps
import LTF.UG1.AbsoluteTuple

/-! Agreement at a pair of truth sets on a common tuple. -/

namespace LTF.UG1.Absolute.Local
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open AtomicClause (maps)
open LTF.UG1.Fixed (Rel)
open LTF.UG1.Limit (fresh)
set_option maxRecDepth 8192

private def cell := iff (query 8 22 10) (query 9 22 10)
private def same := all 22 (imp (mem 22 7) cell)
def agreement := all 10 (imp (maps 10 6 3) same)
def supports := conj (Endpoint.trans 30) (conj (Envelope.allCuts 30)
  (conj (mem 3 30) (conj (mem 6 30) (conj (mem 7 30) (conj (mem 8 30) (mem 9 30))))))

private def context := [mem 10 30,supports]
private def row := mem 22 30::context

private def values : Seq row (iff cell (Rel cell 30)) := by
  have h : Seq row supports := Seq.top.weak.weak
  have c : Seq row (points 22 10) := Seq.pair Seq.top Seq.top.weak
  have k := (Seq.mp.liftTree entries).mp h.first
  have x : Seq row (atEntry 8 22 10) :=
    ((k.inst 8 (by decide +kernel)).inst 22 (by decide +kernel)).inst 10 (by decide +kernel)
  have y : Seq row (atEntry 9 22 10) :=
    ((k.inst 9 (by decide +kernel)).inst 22 (by decide +kernel)).inst 10 (by decide +kernel)
  have v := h.second.second.second.second.second
  have a := x.mp v.first
  have b := y.mp v.second
  have f : Seq row (imp cell (Rel cell 30)) := by
    have w : Seq (cell::row) cell := Seq.top
    exact Seq.intro (Seq.pair
      (Seq.intro (b.first.weak.weak.mp (w.first.weak.mp
        ((a.second.mp c).weak.weak.mp Seq.top))).second)
      (Seq.intro (a.first.weak.weak.mp (w.second.weak.mp
        ((b.second.mp c).weak.weak.mp Seq.top))).second))
  have g : Seq row (imp (Rel cell 30) cell) := by
    have w : Seq (Rel cell 30::row) (Rel cell 30) := Seq.top
    exact Seq.intro (Seq.pair
      (Seq.intro ((b.second.mp c).weak.weak.mp
        (w.first.weak.mp (a.first.weak.weak.mp Seq.top).second)))
      (Seq.intro ((a.second.mp c).weak.weak.mp
        (w.second.weak.mp (b.first.weak.weak.mp Seq.top).second))))
  exact Seq.pair f g

private def compare : Seq context (iff same (Rel same 30)) := by
  have h : Seq context supports := Seq.top.weak
  have t : Seq context (imp (mem 7 30) (all 41 (imp (mem 41 7) (mem 41 30)))) :=
    h.first.inst 7 (by decide +kernel)
  have s : Seq context (imp (mem 22 7) (mem 22 30)) :=
    (t.mp h.second.second.second.second.first).inst 22 (by decide +kernel)
  have a := values.intro
  have u : Seq context (imp same (Rel same 30)) := by
    have d : Seq (same::context) same := Seq.top
    apply Seq.intro
    apply Seq.gen 22 _ (fresh (by decide +kernel))
    exact Seq.intro (Seq.intro ((a.weak.weak.weak.mp Seq.top.weak).first.mp
      (d.spec.weak.weak.mp Seq.top)))
  have v : Seq context (imp (Rel same 30) same) := by
    let Δ := mem 22 7::Rel same 30::context
    have d : Seq Δ (Rel same 30) := Seq.top.weak
    have r := s.weak.weak.mp (Seq.top : Seq Δ (mem 22 7))
    have e := (a.weak.weak.mp r).second.mp ((d.spec.mp r).mp Seq.top)
    exact Seq.intro (Seq.gen 22 e.intro (fresh (by decide +kernel)))
  exact Seq.pair u v

def abstain : Rule supports (iff agreement (Rel agreement 30)) := by
  have h : Seq [supports] supports := Seq.top
  have a := (Seq.mp.liftTree mapsAbs).mp h.first
  have b : Seq [supports] (atMap 10 6 3) :=
    ((a.inst 10 (by decide +kernel)).inst 6 (by decide +kernel)).inst 3 (by decide +kernel)
  have z : Seq [supports] (tuple 30 6 3 10) :=
    ((((Seq.mp.liftTree tupleIn).inst 30 (by decide +kernel)).inst 6 (by decide +kernel)).inst
      3 (by decide +kernel)).inst 10 (by decide +kernel)
  have n := h.second.second.second.first
  have t := ((z.mp h.second.first).mp n).mp h.second.second.first
  have f : Seq [supports] (imp agreement (Rel agreement 30)) := by
    let Δ := Rel (maps 10 6 3) 30::mem 10 30::agreement::[supports]
    have x : Seq Δ (mem 10 30) := Seq.top.weak
    have u : Seq Δ agreement := Seq.top.weak.weak
    have w := ((b.weak.weak.weak.mp x).mp n.weak.weak.weak).second.mp Seq.top
    have k := (compare.intro.weak.weak.weak.mp x).first.mp (u.spec.mp w)
    exact Seq.intro (Seq.gen 10 k.intro.intro (fresh (by decide +kernel)))
  have g : Seq [supports] (imp (Rel agreement 30) agreement) := by
    let Δ := maps 10 6 3::Rel agreement 30::[supports]
    have x := t.weak.weak.mp (Seq.top : Seq Δ (maps 10 6 3))
    have u : Seq Δ (Rel agreement 30) := Seq.top.weak
    have w := ((b.weak.weak.mp x).mp n.weak.weak).first.mp Seq.top
    have k := (compare.intro.weak.weak.mp x).second.mp ((u.spec.mp x).mp w)
    exact Seq.intro (Seq.gen 10 k.intro (fresh (by decide +kernel)))
  exact (Seq.pair f g).intro.proof

end LTF.UG1.Absolute.Local
