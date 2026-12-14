import LTF.UG1.StageTest

/-! Transfer the entire hierarchy equation. The restriction of a
universal quantifier can be dropped here because a positive test on
either side forces the element into the ambient level. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Limit (fresh)
set_option maxRecDepth 16384

namespace Compare
open Absolute.Local (entries atEntry wit unpack points)

private def facts (i j : Nat) := Absolute.Local.test (query 52 i j) i j
private def lookupRule : Rule hyp (facts 1 3) := by
  have h : Seq [hyp] hyp := Seq.top
  have e : Seq [hyp] (atEntry 52 1 3) :=
    ((((Seq.mp.liftTree entries).mp h.first.first).inst 52 (by decide +kernel)).inst 1
      (by decide +kernel)).inst 3 (by decide +kernel)
  exact (e.mp h.second).intro.proof

private def ruleIn : Rule hyp (imp (Endpoint.rule 52) (Fixed.Rel (Endpoint.rule 52) 30)) := by
  let Γ := [Fixed.Rel (query 52 1 3) 30, mem 3 30, mem 1 30, Endpoint.rule 52,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak.weak.weak
  have d : Seq Γ (Endpoint.rule 52) := Seq.top.weak.weak.weak
  have k := (Seq.mp.liftTree lookupRule).mp h
  have x := (k.second.mp (Seq.pair Seq.top.weak.weak Seq.top.weak)).mp Seq.top
  have b := ((Seq.mp.liftTree forward).mp h).mp (d.spec.spec.mp x)
  have z := Seq.gen 3 b.intro.intro (fresh (by decide +kernel))
  exact (Seq.gen 1 z.intro (fresh (by decide +kernel))).intro.intro.proof

private def ruleOut : Rule hyp (imp (Fixed.Rel (Endpoint.rule 52) 30) (Endpoint.rule 52)) := by
  let Γ := [query 52 1 3,Fixed.Rel (Endpoint.rule 52) 30,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak
  have d : Seq Γ (Fixed.Rel (Endpoint.rule 52) 30) := Seq.top.weak
  have k := ((Seq.mp.liftTree lookupRule).mp h).first.mp Seq.top
  have y := (((d.spec.mp k.first.first).spec.mp k.first.second).mp k.second)
  have z := (((Seq.mp.liftTree reverse).mp h).mp k.first.second).mp y
  exact (Seq.gen 1 (Seq.gen 3 z.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.intro.proof

def total := all 36 (imp (mem 36 60) (ex 37 (query 52 36 37)))

private def row : Rule hyp (facts 36 37) := by
  have h : Seq [hyp] hyp := Seq.top
  have e : Seq [hyp] (atEntry 52 36 37) :=
    ((((Seq.mp.liftTree entries).mp h.first.first).inst 52 (by decide +kernel)).inst 36
      (by decide +kernel)).inst 37 (by decide +kernel)
  exact (e.mp h.second).intro.proof

private def totalIn : Rule hyp (imp total (Fixed.Rel total 30)) := by
  let Γ := [mem 36 60,mem 36 30,total,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak.weak
  have d : Seq Γ total := Seq.top.weak.weak
  have p := (Seq.mp.liftTree row).mp h
  have q : Seq Γ (Fixed.Rel (ex 37 (query 52 36 37)) 30) := by
    apply Seq.obtainEx (d.spec.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    have v := p.first.weak.mp Seq.top
    exact wit v.first.second v.second
  exact (Seq.gen 36 q.intro.intro (fresh (by decide +kernel))).intro.intro.proof

private def totalOut : Rule hyp (imp (mem 60 30) (imp (Fixed.Rel total 30) total)) := by
  let Γ := [mem 36 60,Fixed.Rel total 30,mem 60 30,hyp]
  have h : Seq Γ hyp := Seq.top.weak.weak.weak
  have d : Seq Γ (Fixed.Rel total 30) := Seq.top.weak
  have t : Seq Γ (imp (mem 60 30) (all 41 (imp (mem 41 60) (mem 41 30)))) :=
    h.first.first.inst 60 (by decide +kernel)
  have y : Seq Γ (imp (mem 36 60) (mem 36 30)) :=
    (t.mp Seq.top.weak.weak).inst 36 (by decide +kernel)
  have m := y.mp Seq.top
  have p := (Seq.mp.liftTree row).mp h
  have q : Seq Γ (ex 37 (query 52 36 37)) := by
    apply unpack ((d.spec.mp m).mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 ((p.second.weak.mp (Seq.pair m.weak Seq.top.first)).mp Seq.top.second)
  exact (Seq.gen 36 q.intro (fresh (by decide +kernel))).intro.intro.intro.proof

def localStage (u a x : Nat) := ex 52 (conj (mem 52 u) (core a x 52))

def enter : Rule (closedUnder 30) (imp (localStage 30 60 61) (Fixed.Rel (stage 60 61) 30)) := by
  let Γ := [conj (mem 52 30) (core 60 61 52),localStage 30 60 61,closedUnder 30]
  have h : Seq Γ (closedUnder 30) := Seq.top.weak.weak
  have d : Seq Γ (conj (mem 52 30) (core 60 61 52)) := Seq.top
  have e : Seq Γ (atEntry 52 60 61) :=
    ((((Seq.mp.liftTree entries).mp h.first).inst 52 (by decide +kernel)).inst 60
      (by decide +kernel)).inst 61 (by decide +kernel)
  have k := ((e.mp d.first).first.mp d.second.first).second
  have a := Seq.pair h d.first
  have f := ((Seq.mp.liftTree totalIn).mp a).mp d.second.second.first
  have g := ((Seq.mp.liftTree ruleIn).mp a).mp d.second.second.second
  have w : Seq Γ (Fixed.Rel (stage 60 61) 30) := wit d.first (Seq.pair k (Seq.pair f g))
  have b : Seq [localStage 30 60 61,closedUnder 30] (Fixed.Rel (stage 60 61) 30) :=
    Seq.obtainEx Seq.top w (fresh (by decide +kernel)) (by decide +kernel)
  exact b.intro.intro.proof

def leave : Rule (closedUnder 30) (imp (points 60 61)
    (imp (Fixed.Rel (stage 60 61) 30) (stage 60 61))) := by
  let p := conj (mem 52 30) (Fixed.Rel (core 60 61 52) 30)
  let Γ := [p,Fixed.Rel (stage 60 61) 30,points 60 61,closedUnder 30]
  have h : Seq Γ (closedUnder 30) := Seq.top.weak.weak.weak
  have d : Seq Γ p := Seq.top
  have t : Seq Γ (points 60 61) := Seq.top.weak.weak
  have e : Seq Γ (atEntry 52 60 61) :=
    ((((Seq.mp.liftTree entries).mp h.first).inst 52 (by decide +kernel)).inst 60
      (by decide +kernel)).inst 61 (by decide +kernel)
  have k := ((e.mp d.first).second.mp t).mp d.second.first
  have a := Seq.pair h d.first
  have f := (((Seq.mp.liftTree totalOut).mp a).mp t.first).mp d.second.second.first
  have g := ((Seq.mp.liftTree ruleOut).mp a).mp d.second.second.second
  have w : Seq Γ (stage 60 61) := Seq.witness 52 (Seq.pair k (Seq.pair f g))
  have b : Seq [Fixed.Rel (stage 60 61) 30,points 60 61,closedUnder 30] (stage 60 61) :=
    unpack Seq.top w (fresh (by decide +kernel)) (by decide +kernel)
  exact b.intro.intro.intro.proof

end Compare
end LTF.UG1.Stage
