import LTF.UG1.RelComparison

/-! Turn the comparison induction into inclusion of clean truth graphs.
At a fixed pair, both signed child obligations are the very same
carryRule. Comparing in each order therefore identifies the relations. -/
namespace LTF.UG1.Rel
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 16384

namespace Truth

private def promote : Rule (sub 86 89) (carries 86 89 54) := by
  let Γ := [query 86 54 47,valid,sub 86 89]
  have h : Seq Γ (sub 86 89) := Seq.top.weak.weak
  have i : Seq Γ (imp (mem 16 86) (mem 16 89)) := h.inst 16 (by decide +kernel)
  have d : Seq Γ (query 89 54 47) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 16 (Seq.pair (i.weak.mp Seq.top.first) Seq.top.second)
  exact (Seq.gen 47 d.intro.intro (clearSlots (by decide +kernel))).intro.proof

private def readBack : Rule (clean 88) (imp (allCarry 88 91) (sub 88 91)) := by
  let Γ := [mem 0 88,allCarry 88 91,clean 88]
  have a : Seq Γ (allCarry 88 91) := Seq.top.weak
  have c : Seq Γ (clean 88) := Seq.top.weak.weak
  have r : Seq Γ (imp (mem 54 101) (carries 88 91 54)) := a.inst 54 (by decide +kernel)
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 BoundedGraph.unique)))
  have u : Seq Γ (imp (op 16 54 55) (imp (op 0 54 55) (eq 16 0))) :=
    ((((Seq.mp.liftTree t).inst 16 (by decide +kernel)).inst 0 (by decide +kernel)).inst 54 (by decide +kernel)).inst 55 (by decide +kernel)
  have z : Seq Γ (mem 0 91) := by
    apply Seq.obtainEx (c.spec.mp Seq.top) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let w := cell 30 0 54 55
    let Δ := w::ex 55 w::Γ
    have g : Seq Δ w := Seq.top
    have m : Seq Δ (query 88 54 55) :=
      existsAt 0 (Seq.pair Seq.top.weak.weak g.second.second) (by decide +kernel)
    have e : Seq Δ (imp (Tuple.maps 55 100 30) (imp (query 88 54 55) (query 91 54 55))) :=
      (r.weak.weak.mp g.first).inst 55 (by decide +kernel)
    apply Seq.obtainEx ((e.mp g.second.first).mp m) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (mem 16 91) (op 16 54 55)
    have y : Seq (p::Δ) p := Seq.top
    have v := (u.weak.weak.weak.mp y.second).mp g.second.second.weak
    exact eqMove v y.first rfl
  exact (Seq.gen 0 z.intro (clearSlots (by decide +kernel))).intro.intro.proof

def monotone : Monotone := by
  let Γ := [le 86 87 89 90,step 89 90 91,step 86 87 88,language]
  have h : Seq Γ (le 86 87 89 90) := Seq.top
  have a : Seq Γ (step 86 87 88) := Seq.top.weak.weak
  have b : Seq Γ (step 89 90 91) := Seq.top.weak
  have k : Seq Γ (imp (sub 90 87) (carries 90 87 54)) :=
    ((Seq.mp.liftTree (Tree.generalize 86 (Tree.generalize 89 promote))).inst 90
      (by decide +kernel)).inst 87 (by decide +kernel)
  have t := Seq.pair ((Seq.mp.liftTree promote).mp h.first) (k.mp h.second)
  have y : Seq Γ (all 54 (link 86 87 88 89 90 91 54)) :=
    Seq.gen 54 (Seq.intro t.weak) (clearSlots (by decide +kernel))
  have d : Seq Γ Compare.input := Seq.pair Seq.top.weak.weak.weak (Seq.pair a (Seq.pair b y))
  have r := (Seq.mp.liftTree Compare.derive).mp d
  exact (((Seq.mp.liftTree readBack).mp a.first).mp r).intro.intro.intro.intro.proof

private def carryRule := Tree.generalize 86 (Tree.generalize 87 (Tree.generalize 88
  (Tree.generalize 89 (Tree.generalize 90 (Tree.generalize 91 Compare.derive)))))

private def oneSide : Rule language (imp (fixed 80 81) (sub 80 81)) := by
  let Γ := [fixed 80 81,language]
  have h : Seq Γ (fixed 80 81) := Seq.top
  have k : Seq Γ (imp (compareAt 80 81 80 81 80 81) (allCarry 80 81)) :=
    ((((((Seq.mp.liftTree carryRule).inst 80 (by decide +kernel)).inst 81
      (by decide +kernel)).inst 80 (by decide +kernel)).inst 81 (by decide +kernel)).inst 80
      (by decide +kernel)).inst 81 (by decide +kernel)
  have g : Seq Γ (all 54 (link 80 81 80 81 80 81 54)) :=
    Seq.gen 54 (Seq.intro (Seq.pair Seq.top Seq.top)) (clearSlots (by decide +kernel))
  have d := k.mp (Seq.pair Seq.top.weak (Seq.pair h.first (Seq.pair h.second g)))
  have e : Seq Γ (imp (clean 80) (imp (allCarry 80 81) (sub 80 81))) :=
    ((Seq.mp.liftTree (Tree.generalize 88 (Tree.generalize 91 readBack))).inst 80
      (by decide +kernel)).inst 81 (by decide +kernel)
  exact ((e.mp h.first.first).mp d).intro.intro.proof

private def diagonal : Rule language (imp (fixed 80 81) (step 80 80 80)) := by
  let Γ := [fixed 80 81,language]
  have h : Seq Γ (fixed 80 81) := Seq.top
  have v : Seq Γ language := Seq.top.weak
  have a := ((Seq.mp.liftTree oneSide).mp v).mp h
  have f : Seq Γ (all 80 (all 83 (imp language (imp (fixed 80 83) (sub 80 83))))) :=
    fastAlign (Seq.mp.liftTree (Tree.generalize 80 (Tree.generalize 81 oneSide))) (by decide +kernel)
  have t : Seq Γ (imp language (imp (fixed 81 80) (sub 81 80))) :=
    (f.inst 81 (by decide +kernel)).inst 80 (by decide +kernel)
  have b := (t.mp v).mp (Seq.pair h.second h.first)
  have e : Seq Γ (imp (all 2 (iff (mem 2 81) (mem 2 80))) (eq 81 80)) :=
    ((Seq.ax .ext).inst 81 (by decide +kernel)).inst 80 (by decide +kernel)
  have k := Seq.gen 0 (Seq.pair b.spec a.spec) (clearSlots (by decide +kernel))
  have z := e.mp (fastConvert k (by decide +kernel))
  have r : Seq Γ (step 80 80 80) := eqMove z h.first (by decide +kernel)
  exact r.intro.intro.proof

private def singleTruth (s : Supply) : Rule env (ex 102 left) := by
  have a : Seq [env] env := Seq.top
  have p := (Seq.mp.liftTree (fixedPoint s monotone)).mp a
  have k := (Seq.mp.liftTree diagonal).mp a.second
  have z : Seq [env] (ex 80 (step 80 80 80)) := by
    apply Seq.obtainEx p _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 80 (k.weak.weak.mp Seq.top)
  have v : Seq [env] (ex 102 left) := fastAlign z (by decide +kernel)
  exact v.intro.proof

def bothTruth (s : Supply) : Satisfaction := by
  have h : Seq [env] env := Seq.top
  have a := (Seq.mp.liftTree (singleTruth s)).mp h
  have u : Seq [env] (imp env (ex 102 (left.change 30 91))) :=
    (Seq.mp.liftTree (Tree.generalize 30 (singleTruth s))).inst 91 (by decide +kernel)
  have b : Seq [env] (ex 103 right) := fastAlign (u.mp h) (by decide +kernel)
  have z : Seq [env] (ex 102 (ex 103 (conj left right))) := by
    apply Seq.obtainEx a _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx b.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 102 (Seq.witness 103 (Seq.pair Seq.top.weak Seq.top))
  exact z.intro.proof

end Truth
end LTF.UG1.Rel
