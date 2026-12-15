import LTF.UG3.CodePair
import LTF.UG3.Layers
import LTF.UG3.Cofinal
import LTF.UG3.OmegaTests

/-! The witness in aboveOmega is a limit ordinal. Its order is
inherited from the outer ordinal. Its no-last-element property uses
successor closure of the internal natural-number predicate. -/
namespace LTF.UG3.CodeClosure
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open TruthBound (stage)
open Cofinal (unbounded)
set_option maxRecDepth 8192

def above := OpenB.read (B.EmbeddingFormula.aboveOmega (201 : Fin 202))
def omegaSet := all 60 (iff (mem 60 116) (natAt 60))
def atOmega := conj (mem 116 201) omegaSet
def omegaWitness : Rule above (ex 116 atOmega) := Alpha.sound 140 _ _ (by decide +kernel)

private def inhabitedOmega : Rule omegaSet (neg (vacuous 116)) := by
  let Γ := [vacuous 116,omegaSet]
  have z : Seq Γ (ex 0 (vacuous 0)) := Seq.ax .empty
  have h : Seq Γ omegaSet := Seq.top.weak
  have t : Seq Γ (vacuous 116) := Seq.top
  have a : Seq Γ (iff (mem 0 116) (natAt 0)) := h.inst 0 (by decide)
  have b : Seq Γ (imp (vacuous 0) (natAt 0)) := (Seq.mp.liftTree Induction.natBase).inst 0 (by decide)
  have d : Seq Γ (neg (mem 0 116)) := t.inst 0 (by decide)
  have m : Seq Γ (neg (vacuous 0)) := Seq.deny
    (a.second.weak.mp (b.weak.mp Seq.top)) d.weak
  have n := Seq.gen 0 m (fresh (by decide))
  exact (Seq.deny n z).intro.proof

private def higher : Rule omegaSet (unbounded 116) := by
  let Γ := [mem 33 116,omegaSet]
  have h : Seq Γ omegaSet := Seq.top.weak
  have a : Seq Γ (iff (mem 33 116) (natAt 33)) := h.inst 33 (by decide)
  have b : Seq Γ (iff (mem 34 116) (natAt 34)) := h.inst 34 (by decide)
  have t : Seq Γ (imp (natAt 33) (all 5 (imp (succAt 33 5) (natAt 5)))) :=
    (Seq.mp.liftTree Induction.natStep).inst 33 (by decide)
  have v : Seq Γ (imp (succAt 33 34) (natAt 34)) :=
    (t.mp (a.first.mp Seq.top)).inst 34 (by decide)
  have y : Seq Γ (ex 51 (succAt 33 51)) :=
    (Seq.mp.liftTree (.generalize 116 Layers.makeSuccessor)).inst 33 (by decide)
  have u : Seq Γ (ex 34 (succAt 33 34)) := Alpha.convert y (by decide)
  have w : Seq Γ (ex 34 (conj (mem 34 116) (mem 33 34))) := by
    apply Seq.obtainEx u _ (fresh (by decide)) (by decide)
    let Δ := succAt 33 34::Γ
    have r : Seq Δ (succAt 33 34) := Seq.top
    have e : Seq Δ (iff (mem 33 34) (imp (neg (mem 33 33)) (eq 33 33))) :=
      r.inst 33 (by decide)
    have k := e.second.mp (Seq.intro (Seq.ax (.refl 33)))
    exact Seq.witness 34 (Seq.pair (b.second.weak.mp (v.weak.mp r)) k)
  exact (Seq.gen 33 w.intro (fresh (by decide))).intro.proof

private def ordinalData := conj (Endpoint.trans 116)
  (conj (all 64 (imp (mem 64 116) (Endpoint.trans 64))) (RankHeight.linear 116))
private def ord : Rule stage (imp (mem 116 201) ordinalData) := by
  let Γ := [mem 116 201,stage]
  have u : Seq Γ stage := Seq.top.weak
  have h := u.first.first
  have a : Seq Γ (Endpoint.trans 201) := Alpha.convert h.first (by decide)
  have b : Seq Γ (RankHeight.linear 201) := Alpha.convert h.second.second (by decide)
  have c : Seq Γ (LimitPair.down.change 30 201) := Alpha.convert h.second.first (by decide)
  have s : Seq Γ (imp (mem 116 201) (Endpoint.trans 116)) := c.inst 116 (by decide)
  have k : Seq Γ (imp (mem 116 201) (all 41 (imp (mem 41 116) (mem 41 201)))) :=
    a.inst 116 (by decide)
  have t := k.mp Seq.top
  have i : Seq Γ (imp (mem 64 116) (mem 64 201)) := t.inst 64 (by decide)
  have j : Seq Γ (imp (mem 64 201) (Endpoint.trans 64)) := c.inst 64 (by decide)
  have d := Seq.gen 64 (Seq.intro (j.weak.mp (i.weak.mp Seq.top))) (fresh (by decide))
  have l : Seq Γ (imp (mem 34 116) (mem 34 201)) := t.inst 34 (by decide)
  have r : Seq Γ (imp (mem 35 116) (mem 35 201)) := t.inst 35 (by decide)
  let p := conj (mem 34 116) (mem 35 116)
  have v : Seq (p::Γ) p := Seq.top
  have z := b.spec.spec.weak.mp (Seq.pair (l.weak.mp v.first) (r.weak.mp v.second))
  have m := Seq.gen 34 (Seq.gen 35 z.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.pair (s.mp Seq.top) (Seq.pair d m)).intro.intro.proof

def limit : Rule stage (imp atOmega Interpolation.lim) := by
  let Γ := [atOmega,stage]
  have h : Seq Γ atOmega := Seq.top
  have d := ((Seq.mp.liftTree ord).mp Seq.top.weak).mp h.first
  have a := (Seq.mp.liftTree inhabitedOmega).mp h.second
  have b := (Seq.mp.liftTree higher).mp h.second
  let p := conj ordinalData (conj (neg (vacuous 116)) (unbounded 116))
  exact ((Seq.mp.liftTree (Alpha.sound 64 p Interpolation.lim (by decide))).mp
    (Seq.pair d (Seq.pair a b))).intro.intro.proof

def includes : Rule stage (imp above (Natural.includes 200)) := by
  let Γ := [above,stage]
  have h : Seq Γ stage := Seq.top.weak
  have k : Seq Γ (imp stage (all 34 (imp (mem 34 201) (mem 34 200)))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize 30 Interpolation.onLevel))).inst 201
      (by decide)).inst 200 (by decide)
  have t : Seq Γ (imp (mem 116 201) (mem 116 200)) := (k.mp h).inst 116 (by decide)
  let p := ex 116 (conj (mem 116 200) omegaSet)
  have d : Seq Γ p := by
    apply Seq.obtainEx ((Seq.mp.liftTree omegaWitness).mp Seq.top) _ (fresh (by decide)) (by decide)
    have a : Seq (atOmega::Γ) atOmega := Seq.top
    exact Seq.witness 116 (Seq.pair (t.weak.mp a.first) a.second)
  exact ((Seq.mp.liftTree (Alpha.sound 72 p (Natural.includes 200) (by decide))).mp d).intro.intro.proof

end LTF.UG3.CodeClosure
