import LTF.UG1.AbsoluteLevels
import LTF.UG1.AbsoluteLanguage

/-! The two ambient levels satisfy all closure premises for syntax,
truth and agreement. Use the smaller Vγ for the inner witness in both
levels. Its own copy of omega comes from the given bound on γ. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open LTF.U1.Geometry
open LTF.UG1.Rel (fastConvert existsAt)
open Local (ambient omega)

def available (u : Nat) := conj (closure u) (conj (basis u) (Local.base u))

private def omegaUp : Rule (all 34 (imp (mem 34 1) (mem 34 3)))
    (imp (omega 1) (omega 3)) := by
  let s := all 34 (imp (mem 34 1) (mem 34 3))
  let Γ := [omega 1,s]
  have h : Seq Γ s := Seq.top.weak
  have i : Seq Γ (imp (mem 68 1) (mem 68 3)) := h.inst 68 (by decide +kernel)
  have z : Seq Γ (omega 3) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 68 (Seq.pair (i.weak.mp Seq.top.first) Seq.top.second)
  exact z.intro.intro.proof

private def bottom := conj OpenB.low OpenB.domainStage
private def first : Rule bottom (imp (omega 1) (ambient 3)) := by
  have h : Seq [bottom] bottom := Seq.top
  have k := (Seq.mp.liftTree FixedCut.domain).mp h
  have t := (Seq.mp.liftTree OpenB.transitiveDomain).mp h
  have v := (Seq.mp.liftTree OpenB.domainPairs).mp h
  have w := (Seq.mp.liftTree omegaUp).mp k.first
  exact (Seq.pair t.weak (Seq.pair (w.weak.mp Seq.top) v.weak)).intro.intro.proof

private def introduce : Rule (profile 3) (imp (mem 67 3) (imp (ambient 67) (available 3))) := by
  let Γ := [ambient 67,mem 67 3,profile 3]
  have h : Seq Γ (profile 3) := Seq.top.weak.weak
  have i : Seq Γ (mem 67 3) := Seq.top.weak
  have a : Seq Γ (ambient 67) := Seq.top
  have s : Seq Γ (imp (mem 67 3) (all 41 (imp (mem 41 67) (mem 41 3)))) :=
    h.first.first.inst 67 (by decide +kernel)
  have f : Seq Γ (all 34 (imp (mem 34 67) (mem 34 3))) := Alpha.convert (s.mp i) (by decide +kernel)
  have e : Seq Γ (imp (all 34 (imp (mem 34 67) (mem 34 3))) (imp (omega 67) (omega 3))) :=
    (Seq.mp.liftTree (Tree.generalize 1 omegaUp)).inst 67 (by decide +kernel)
  have w := (e.mp f).mp a.second.first
  have y : Seq Γ (ambient 3) := Seq.pair h.first.first (Seq.pair w h.second.second.second)
  have c : Seq Γ (Local.base 3) :=
    Seq.pair y (Seq.pair h.second.second.first (Seq.witness 67 (Seq.pair i a)))
  have d : Seq Γ (available 3) := Seq.pair h.first (Seq.pair (Seq.pair y h.second.first) c)
  exact d.intro.intro.intro.proof

private def inner : Rule restricted (ambient 30) := by
  have h : Seq [restricted] restricted := Seq.top
  have d := h.first.second.first
  have a : Seq [restricted] (level 27 30) :=
    fastConvert (Seq.pair d.first h.first.second.second.first) (by decide +kernel)
  have b : Seq [restricted] (omega 27) := fastConvert d.second.first (by decide +kernel)
  have k : Seq [restricted] (imp (level 27 30) (imp (omega 27) (ambient 30))) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 first))).inst 27
      (by decide +kernel)).inst 30 (by decide +kernel)
  exact ((k.mp a).mp b).intro.proof

def levelsReady : Rule restricted (conj (available 84) (available 85)) := by
  let Γ := [restricted]
  have h : Seq Γ restricted := Seq.top
  have d := h.first.first.second.first
  have l : Seq Γ (level 82 84) :=
    fastConvert (Seq.pair d.first d.second.second.second.second.first) (by decide +kernel)
  have r : Seq Γ (level 83 85) :=
    fastConvert (Seq.pair d.second.first d.second.second.second.second.second) (by decide +kernel)
  have s : Seq Γ (imp (level 82 84) (profile 84)) :=
    ((Seq.mp.liftTree propertiesAt).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)
  have t : Seq Γ (imp (level 83 85) (profile 85)) :=
    ((Seq.mp.liftTree propertiesAt).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)
  have k := (((Seq.mp.liftTree lowerRank).mp l).mp r).mp d.second.second.second.first
  have a := ((Seq.mp.liftTree Rel.contained).mp h.first).first
  have w := (Seq.mp.liftTree inner).mp h
  have u : Seq Γ (imp (mem 84 85) (all 41 (imp (mem 41 84) (mem 41 85)))) :=
    (t.mp r).first.first.inst 84 (by decide +kernel)
  have v : Seq Γ (imp (mem 30 84) (mem 30 85)) := (u.mp k).inst 30 (by decide +kernel)
  let e := Tree.generalize 3 (Tree.generalize 67 introduce)
  have f : Seq Γ (imp (profile 84) (imp (mem 30 84) (imp (ambient 30) (available 84)))) :=
    ((Seq.mp.liftTree e).inst 84 (by decide +kernel)).inst 30 (by decide +kernel)
  have g : Seq Γ (imp (profile 85) (imp (mem 30 85) (imp (ambient 30) (available 85)))) :=
    ((Seq.mp.liftTree e).inst 85 (by decide +kernel)).inst 30 (by decide +kernel)
  exact (Seq.pair (((f.mp (s.mp l)).mp a).mp w) (((g.mp (t.mp r)).mp (v.mp a)).mp w)).intro.proof

end LTF.UG1.Absolute.Truth
