import LTF.UG1.AbsoluteRead

/-! Assignment updates and the quantifier clause. In the outward
direction tuple closure re-enters the ambient set at each update. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Local (entries points test atEntry wit unpack mapsAbs atMap)
open LTF.UG1.Rel.RelSyntax (lookup off update quantify)

private def old : Seq ctx (test (query 47 36 37) 36 37) := by
  have a : Seq ctx (atEntry 47 36 37) :=
    ((rules.inst 47 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  exact a.mp Seq.top

private def nextCtx := mem 48 30::ctx
private def newValue : Seq nextCtx (test (query 48 36 37) 36 37) := by
  have a : Seq nextCtx (atEntry 48 36 37) :=
    ((rules.weak.inst 48 (by decide +kernel)).inst 36 (by decide +kernel)).inst 37 (by decide +kernel)
  exact a.mp Seq.top

private def offClause := off 47 48 54
private def request := conj (neg (eq 36 54)) (query 47 36 37)
private def outside : Seq nextCtx (iff offClause (here offClause)) := by
  have l : Seq (offClause::nextCtx) (here offClause) := by
    apply Seq.gen 36 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 37 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Δ := here request::mem 37 30::mem 36 30::offClause::nextCtx
    have p : Seq Δ (here request) := Seq.top
    have h : Seq Δ offClause := Seq.top.weak.weak.weak
    have s : Seq Δ (points 36 37) := Seq.pair Seq.top.weak.weak Seq.top.weak
    have x := (old.second.weak.weak.weak.weak.weak.mp s).mp p.second
    have y := h.spec.spec.mp (Seq.pair p.first x)
    exact (newValue.first.weak.weak.weak.weak.mp y).second
  have r : Seq (here offClause::nextCtx) offClause := by
    apply Seq.gen 36 _ (clearSlots (by decide +kernel))
    apply Seq.gen 37 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    let Δ := request::here offClause::nextCtx
    have p : Seq Δ request := Seq.top
    have h : Seq Δ (here offClause) := Seq.top.weak
    have x := old.first.weak.weak.weak.mp p.second
    have y := ((h.spec.mp x.first.first).spec.mp x.first.second).mp (Seq.pair p.first x.second)
    exact (newValue.second.weak.weak.mp x.first).mp y
  exact Seq.pair l.intro r.intro

private def changeAt := update 47 48 54 100 70
private def updateEq : Seq nextCtx (iff changeAt (here changeAt)) := by
  have h : Seq nextCtx (atMap 48 100 70) :=
    ((((Seq.mp.liftTree mapsAbs).mp trans.weak).inst 48 (by decide +kernel)).inst 100
      (by decide +kernel)).inst 70 (by decide +kernel)
  exact combine ((h.mp Seq.top).mp outer.second.first.weak) outside

private def nextIn : Seq ctx (imp changeAt (mem 48 30)) := by
  have k : Seq ctx (imp base (imp (Tuple.maps 48 100 70) (mem 48 30))) :=
    (Seq.mp.liftTree (Tree.generalize 47 mapsIn)).inst 48 (by decide +kernel)
  exact Seq.intro ((k.mp outer).weak.mp Seq.top.first)

private def binder := quantify 47 54 100 70 86 55
def allValue : Seq ctx (imp (mem 55 30) (iff binder (here binder))) := by
  have a : Seq ctx (atEntry 86 55 48) :=
    ((rules.inst 86 (by decide +kernel)).inst 55 (by decide +kernel)).inst 48 (by decide +kernel)
  have k := a.mp outer.second.second.second.second
  have s : Seq (mem 55 30::ctx) (mem 55 30) := Seq.top
  have l : Seq (binder::mem 55 30::ctx) (here binder) := by
    apply Seq.gen 48 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Δ := here changeAt::mem 48 30::binder::mem 55 30::ctx
    have h : Seq Δ binder := Seq.top.weak.weak
    have x := (updateEq.intro.weak.weak.weak.weak.mp
      (Seq.top.weak : Seq Δ (mem 48 30))).second.mp Seq.top
    exact (k.first.weak.weak.weak.weak.mp (h.spec.mp x)).second
  have r : Seq (here binder::mem 55 30::ctx) binder := by
    apply Seq.gen 48 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    let Δ := changeAt::here binder::mem 55 30::ctx
    have h : Seq Δ (here binder) := Seq.top.weak
    have m := nextIn.weak.weak.weak.mp (Seq.top : Seq Δ changeAt)
    have x := (updateEq.intro.weak.weak.weak.mp m).first.mp Seq.top
    have y := (h.spec.mp m).mp x
    exact (k.second.weak.weak.weak.mp (Seq.pair s.weak.weak m)).mp y
  exact (Seq.pair l.intro r.intro).intro

end LTF.UG1.Absolute.Truth
