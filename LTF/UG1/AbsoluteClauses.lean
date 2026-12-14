import LTF.UG1.AbsoluteBinary
import LTF.UG1.RelBound

/-! Combine the five clauses and the domain of the truth graph. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open Local (checked atMap mapsAbs pairAt pairs wit unpack)
open LTF.UG1.Rel.RelSyntax (tag denial negativeRule clauses laws)
open LTF.UG1.Rel.Truth (cell carrier)

private def denied := negativeRule 47 101 86
private def negated : Seq ctx (iff denied (here denied)) := by
  have r : Seq ctx (imp (mem 54 30) (checked (tag 2 56 54) 56)) :=
    (((Seq.mp.liftTree (Local.tagAbs 2 (by decide +kernel))).mp outer.first.first).inst 54
      (by decide +kernel)).inst 56 (by decide +kernel)
  have l : Seq (denied::ctx) (here denied) := by
    apply Seq.gen 54 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 56 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Δ := here (denial 101)::mem 56 30::mem 54 30::denied::ctx
    have p : Seq Δ (here (denial 101)) := Seq.top
    have h : Seq Δ denied := Seq.top.weak.weak.weak
    have a : Seq Δ (mem 54 30) := Seq.top.weak.weak
    have b : Seq Δ (mem 56 30) := Seq.top.weak
    have g := ((r.weak.weak.weak.weak.mp a).second.mp b).mp p.second
    have q := equivalent (at56.weak.weak.weak.weak.mp b)
      (reverseNeg (at54.weak.weak.weak.weak.mp a))
    exact q.first.mp (h.spec.spec.mp (Seq.pair p.first g))
  have d : Seq (here denied::ctx) denied := by
    apply Seq.gen 54 _ (clearSlots (by decide +kernel))
    apply Seq.gen 56 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    let Δ := denial 101::here denied::ctx
    have p : Seq Δ (denial 101) := Seq.top
    have h : Seq Δ (here denied) := Seq.top.weak
    have a := in54of101.weak.weak.mp p.first
    have b := (r.weak.weak.mp a).first.mp p.second
    have q := equivalent (at56.weak.weak.mp b.first) (reverseNeg (at54.weak.weak.mp a))
    exact q.second.mp (((h.spec.mp a).spec.mp b.first).mp (Seq.pair p.first b.second))
  exact Seq.pair l.intro d.intro

private def every := laws 100 101 70 86
private def law : Seq [base] (iff every (here every)) := by
  have full := combine equalValue (combine memberValue
    (combine negated (combine arrowValue quantifiedValue)))
  have l : Seq [every,base] (here every) := by
    let Δ := mem 47 30::every::[base]
    have h : Seq Δ every := Seq.top.weak
    have e := (conditional map47 full).intro.weak.weak.mp (Seq.top : Seq Δ (mem 47 30))
    exact Seq.gen 47 (e.first.mp h.spec).intro (clearSlots (by decide +kernel))
  have r : Seq [here every,base] every := by
    let Δ := Tuple.maps 47 100 70::here every::[base]
    have h : Seq Δ (here every) := Seq.top.weak
    have t : Seq Δ base := Seq.top.weak.weak
    have i := ((Seq.mp.liftTree mapsIn).mp t).mp Seq.top
    have e := (conditional map47 full).intro.weak.weak.mp i
    exact Seq.gen 47 ((e.second.mp (h.spec.mp i)).mp Seq.top).intro (clearSlots (by decide +kernel))
  exact Seq.pair l.intro r.intro

private def clean := all 0 (imp (mem 0 86) (carrier 70 0))
private def body := cell 70 0 54 55
private def values : Seq [base] (atMap 55 100 70) := by
  have h : Seq [base] base := Seq.top
  exact ((((Seq.mp.liftTree mapsAbs).mp h.first.first.first).inst 55 (by decide +kernel)).inst 100
    (by decide +kernel)).inst 70 (by decide +kernel)

private def shape : Seq [base] (pairAt 0 54 55) := by
  have h : Seq [base] base := Seq.top
  exact ((((Seq.mp.liftTree pairs).mp h.first.first.first).inst 0 (by decide +kernel)).inst 54
    (by decide +kernel)).inst 55 (by decide +kernel)

private def cleanLaw : Seq [base] (iff clean (here clean)) := by
  have h : Seq [base] base := Seq.top
  have l : Seq [clean,base] (here clean) := by
    apply Seq.gen 0 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    apply Seq.intro
    let Δ := [mem 0 86,mem 0 30,clean,base]
    have t : Seq Δ clean := Seq.top.weak.weak
    have a := shape.weak.weak.weak.mp (Seq.top.weak : Seq Δ (mem 0 30))
    have b : Seq Δ (atMap 55 100 70) := values.weak.weak.weak
    apply Seq.obtainEx (t.spec.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have c : Seq (body::ex 55 body::Δ) body := Seq.top
    have e := a.first.weak.weak.mp c.second.second
    have m := ((b.weak.weak.mp e.first.second).mp h.second.first.weak.weak.weak.weak.weak).first.mp
      c.second.first
    exact wit e.first.first (wit e.first.second (Seq.pair c.first (Seq.pair m e.second)))
  have r : Seq [here clean,base] clean := by
    apply Seq.gen 0 _ (clearSlots (by decide +kernel))
    apply Seq.intro
    let Δ := [mem 0 86,here clean,base]
    have t : Seq Δ (here clean) := Seq.top.weak
    have u : Seq Δ (imp (mem 86 30) (all 41 (imp (mem 41 86) (mem 41 30)))) :=
      h.first.first.first.weak.weak.inst 86 (by decide +kernel)
    have d : Seq Δ (imp (mem 0 86) (mem 0 30)) :=
      (u.mp h.second.second.second.second.weak.weak).inst 0 (by decide +kernel)
    have i := d.mp Seq.top
    have a := shape.weak.weak.mp i
    let p := conj (mem 54 30) (here (ex 55 body))
    let q := conj (mem 55 30) (here body)
    apply unpack ((t.spec.mp i).mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have v : Seq (p::Δ) p := Seq.top
    apply unpack v.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have w : Seq (q::p::Δ) q := Seq.top
    have m := ((values.weak.weak.weak.weak.mp w.first).mp h.second.first.weak.weak.weak.weak).second.mp
      w.second.second.first
    have e := (a.second.weak.weak.mp (Seq.pair v.first.weak w.first)).mp w.second.second.second
    exact Seq.witness 54 (Seq.witness 55 (Seq.pair w.second.first (Seq.pair m e)))
  exact Seq.pair l.intro r.intro

def normalized := conj clean every
def transfer : Rule base (iff normalized (here normalized)) :=
  (combine cleanLaw law).intro.proof

end LTF.UG1.Absolute.Truth
