import LTF.UG3.OmegaOrdinal

/-! The level at the internal set of naturals bounds all syntax
constructors. No enumeration of the codes or of arities is used. -/
namespace LTF.UG3.CodeClosure
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open TruthBound (stage)
set_option maxRecDepth 8192

private def level := conj (mem 116 201) (Narrow.rank 116 117)
private def inner := ((conj OpenB.low OpenB.domainStage).change 1 116).change 3 117
private def containsAll := all 60 (imp (natAt 60) (mem 60 117))
private def container := conj (mem 117 200) (conj containsAll (pairClosed 117))

private def existence : Rule stage (imp (mem 116 201) (ex 117 level)) := by
  have d := Seq.mp.liftTree (Δ:=[]) (.generalize 27 (.generalize 30 Layers.each))
  have a : Seq [] (imp stage (all 116 (imp (mem 116 201) (ex 117 level)))) :=
    (d.inst 201 (by decide)).inst 200 (by decide)
  exact (a.weak.mp Seq.top).spec.intro.proof

private def placement : Rule stage (imp level (mem 117 200)) := by
  let Γ := [level,stage]
  have t : Seq Γ (imp stage (all 128 (all 121 (imp
      (conj (mem 128 201) (Narrow.rank 128 121)) (conj (mem 121 200) (Endpoint.trans 121)))))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 Square.innerLevels))).inst 201
      (by decide)).inst 200 (by decide)
  have u : Seq Γ (imp level (conj (mem 117 200) (Endpoint.trans 117))) :=
    ((t.mp Seq.top.weak).inst 116 (by decide)).inst 117 (by decide)
  exact (u.mp Seq.top).first.intro.intro.proof

private def codes : Rule inner (imp omegaSet (conj containsAll (pairClosed 117))) := by
  let Γ := [omegaSet,inner]
  have h : Seq Γ inner := Seq.top.weak
  have v : Seq Γ omegaSet := Seq.top
  have d : Seq Γ (imp inner (all 34 (imp (mem 34 116) (mem 34 117)))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 Interpolation.onLevel))).inst 116
      (by decide)).inst 117 (by decide)
  have k : Seq Γ (imp inner (pairClosed 117)) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 closedAtLevel))).inst 116
      (by decide)).inst 117 (by decide)
  have a : Seq Γ (imp (mem 60 116) (mem 60 117)) := (d.mp h).inst 60 (by decide)
  have s := Seq.gen 60 (Seq.intro (a.weak.mp (v.spec.second.weak.mp Seq.top))) (fresh (by decide))
  exact (Seq.pair s (k.mp h)).intro.intro.proof

private def valid : Rule stage (imp atOmega (imp level container)) := by
  let Γ := [level,atOmega,stage]
  have h : Seq Γ stage := Seq.top.weak.weak
  have w : Seq Γ atOmega := Seq.top.weak
  have p : Seq Γ level := Seq.top
  have a := ((Seq.mp.liftTree placement).mp h).mp p
  have d : Seq Γ (Narrow.level 116 117) :=
    Seq.pair (((Seq.mp.liftTree limit).mp h).mp w) p.second
  have k : Rule (Narrow.level 116 117) inner := Alpha.sound 96 _ _ (by decide +kernel)
  have c := ((Seq.mp.liftTree codes).mp ((Seq.mp.liftTree k).mp d)).mp w.second
  exact (Seq.pair a c).intro.intro.intro.proof

def close : Rule stage (imp above (ex 8 (conj (mem 8 200) (conj naturals paired)))) := by
  let Γ := [above,stage]
  have h : Seq Γ stage := Seq.top.weak
  have e := (Seq.mp.liftTree existence).mp h
  have k := (Seq.mp.liftTree valid).mp h
  have t : Seq Γ (ex 117 container) := by
    apply Seq.obtainEx ((Seq.mp.liftTree omegaWitness).mp Seq.top) _ (fresh (by decide)) (by decide)
    have w : Seq (atOmega::Γ) atOmega := Seq.top
    apply Seq.obtainEx (e.weak.mp w.first) _ (fresh (by decide)) (by decide)
    exact Seq.witness 117 ((k.weak.mp w).weak.mp Seq.top)
  let q := ex 8 (conj (mem 8 200) (conj naturals paired))
  exact ((Seq.mp.liftTree (Alpha.sound 2 (ex 117 container) q (by decide))).mp t).intro.intro.proof

end LTF.UG3.CodeClosure
