import LTF.UG3.Intersection
import LTF.UG3.CodeClosure

namespace LTF.UG3.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Inward (RankInputs sameIn)
open TruthBound (stage)
open CodeClosure (fresh)
open AtomicClause (lang)
open RankRule (sub)
open Relativize (Same rel)
set_option maxRecDepth 16384

private def atEight (u : RankInputs) : Rule params
    (imp (mem 8 200) (sameIn 200 (generated 8))) := by
  let Γ := [mem 8 200,params]
  have h : Seq Γ params := Seq.top.weak
  have d : Seq Γ (imp (conj stage (conj Natural.hypotheses (TableTest.pair 6 8)))
      (sameIn 200 (generated 8))) :=
    (Seq.mp.liftTree (.generalize 7 (atSeven u))).inst 8 (by decide +kernel)
  exact (d.mp (Seq.pair h.first (Seq.pair h.second.first
    (Seq.pair h.second.second.first Seq.top)))).intro.intro.proof

private def minimum (u : RankInputs) : Rule params (imp (generated 7) (sameIn 200 minimal)) := by
  let Γ := [generated 7,params]
  have h : Seq Γ params := Seq.top.weak
  have c := (((Seq.mp.liftTree enough).mp h.first).mp h.second.second.second).mp Seq.top
  have g := ((Seq.mp.liftTree (atEight u)).mp h).weak.mp (Seq.top (p := mem 8 200))
  have t := h.second.first.first
  have v := Inward.space t.first t.second (by decide) (by decide) (by decide) (by decide)
  have m : Same (mem 8 200::Γ) 200 (sub 7 8) :=
    Relativize.underAll (Relativize.member _ _ _) (Relativize.member _ _ _)
      (v.weak.down h.second.second.second.weak) (fresh (by decide))
  exact (Relativize.universal (TableTest.implies g m) c (fresh (by decide))).intro.intro.proof

def internal (u : RankInputs) : Rule params (sameIn 200 raw) := by
  have t : Seq [params] (sameIn 200 (generated 7)) := (Seq.mp.liftTree (atSeven u)).mp Seq.top
  have k : Seq [generated 7,params] (sameIn 200 minimal) :=
    ((Seq.mp.liftTree (minimum u)).mp Seq.top.weak).mp Seq.top
  exact (Relativize.both t k).intro.proof

private def readLang : Rule lang raw := Alpha.sound 96 _ _ (by decide +kernel)
private def restoreLang : Rule raw lang := Alpha.sound 96 _ _ (by decide +kernel)
private def readInside : Rule (rel 200 lang) (rel 200 raw) := Alpha.sound 172 _ _ (by decide +kernel)
private def restoreInside : Rule (rel 200 raw) (rel 200 lang) := Alpha.sound 172 _ _ (by decide +kernel)

def test (u : RankInputs) : Rule params (sameIn 200 lang) := by
  have h : Seq [params] (sameIn 200 raw) := (Seq.mp.liftTree (internal u)).mp Seq.top
  have a : Seq [lang,params] raw := (Seq.mp.liftTree readLang).mp Seq.top
  have b : Seq [rel 200 lang,params] (rel 200 raw) := (Seq.mp.liftTree readInside).mp Seq.top
  exact (Seq.pair ((Seq.mp.liftTree restoreInside).mp (h.first.weak.mp a)).intro
    ((Seq.mp.liftTree restoreLang).mp (h.second.weak.mp b)).intro).intro.proof

def closedSet := conj (mem 8 200) (conj CodeClosure.naturals CodeClosure.paired)
def bound : Rule stage (imp (ex 8 closedSet) (imp (CodeClosure.natAt 6)
    (imp lang (mem 7 200)))) := by
  let Γ := [lang,CodeClosure.natAt 6,ex 8 closedSet,stage]
  have h : Seq Γ stage := Seq.top.weak.weak.weak
  have p := (Seq.mp.liftTree subsetBound).mp h
  have e : Seq Γ (imp (mem 8 200) (imp (sub 7 8) (mem 7 200))) :=
    (p.inst 8 (by decide)).inst 7 (by decide)
  have y : Seq Γ (mem 7 200) := by
    apply Seq.obtainEx (Seq.top.weak.weak : Seq Γ (ex 8 closedSet)) _
      (fresh (by decide +kernel)) (by decide)
    have t : Seq (closedSet::Γ) closedSet := Seq.top
    have d := (Seq.mp.liftTree CodeClosure.bounded).mp
      (Seq.pair t.second.first (Seq.pair t.second.second (Seq.pair Seq.top.weak.weak Seq.top.weak)))
    have w : Seq (closedSet::Γ) (sub 7 8) := Alpha.convert d (by decide)
    exact (e.weak.mp t.first).mp w
  exact y.intro.intro.intro.intro.proof

end LTF.UG3.Syntax
