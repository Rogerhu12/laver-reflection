import LTF.UG1.StageUnique
import LTF.UG1.Levels

/-! For an index a in the limit λ choose a < b < λ. RankCut at b
supplies an initial hierarchy which belongs to the domain. Transitivity
of b keeps each predecessor in the restricted recursion. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Junk (clearSlots)
open RankRule (H)
set_option maxRecDepth 8192

private def base := conj (conj OpenB.low OpenB.domainStage) (mem 31 1)
private def upper := conj (mem 51 1) (mem 31 51)
private def answer := ex 32 (conj (mem 32 3) (ex 52 (conj (mem 52 3) (core 31 32 52))))
private def hierarchy := conj (RankCut.graph H) RankCut.levels
private def cut := conj ((Truncated.result.change 31 3).change 52 H) (Tuple.maps 53 51 54)

private def higher : Rule base (ex 51 upper) := by
  have h : Seq [base] base := Seq.top
  have t : Seq [base] (all 36 (imp (mem 36 1) (ex 51 (conj (mem 51 1) (mem 36 51))))) :=
    Alpha.convert h.first.first.second.second (by decide +kernel)
  exact ((t.inst 31 (by decide +kernel)).mp h.second).intro.proof

private def restrictedCore : Rule (transitive 51) (imp (mem 31 51)
    (imp (Endpoint.rule H) (imp (query H 31 32) (imp cut (core 31 32 53))))) := by
  let Γ := [cut,query H 31 32,Endpoint.rule H,mem 31 51,transitive 51]
  have t : Seq Γ (transitive 51) := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (mem 31 51) := Seq.top.weak.weak.weak
  have r : Seq Γ (Endpoint.rule H) := Seq.top.weak.weak
  have c : Seq Γ cut := Seq.top
  have l : Seq Γ (imp (conj (transitive 51) (conj (Truncated.definition.change 52 H)
      (Endpoint.rule H))) (Endpoint.rule 53)) :=
    (Seq.mp.liftTree (Tree.generalize 52 Levels.inheritRule)).inst H (by decide +kernel)
  have y := l.mp (Seq.pair t (Seq.pair c.first.first r))
  have a : Seq Γ (imp (mem 31 51) (all 38 (iff (query 53 31 38) (query H 31 38)))) :=
    c.first.second.second.second.inst 31 (by decide +kernel)
  have q : Seq Γ (iff (query 53 31 32) (query H 31 32)) := (a.mp m).inst 32 (by decide +kernel)
  have g : Seq Γ (imp (mem 31 51) (all 2 (imp (mem 2 31) (mem 2 51)))) :=
    t.inst 31 (by decide +kernel)
  have i : Seq Γ (imp (mem 36 31) (mem 36 51)) := (g.mp m).inst 36 (by decide +kernel)
  have s : Seq (mem 36 31::Γ) (ex 37 (query 53 36 37)) := by
    apply Seq.obtainEx (c.second.first.second.spec.weak.mp (i.weak.mp Seq.top)) _
      (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 Seq.top.first
  have z := Seq.gen 36 s.intro (clearSlots (by decide +kernel))
  exact (Seq.pair (q.second.mp Seq.top.weak) (Seq.pair z y)).intro.intro.intro.intro.intro.proof

private def assemble : Rule base (imp hierarchy (imp upper (imp (query H 31 32)
    (imp (query H 51 54) answer)))) := by
  let Γ := [query H 51 54,query H 31 32,upper,hierarchy,base]
  have a : Seq Γ base := Seq.top.weak.weak.weak.weak
  have h : Seq Γ hierarchy := Seq.top.weak.weak.weak
  have i : Seq Γ upper := Seq.top.weak.weak
  have q : Seq Γ (query H 31 32) := Seq.top.weak
  have t : Seq Γ (all 51 (imp (mem 51 1) (transitive 51))) :=
    Alpha.convert a.first.first.first.second.first (by decide +kernel)
  have g := t.spec.mp i.first
  have d : Seq Γ (ex 53 cut) := (h.second.spec.spec.mp (Seq.pair i.first Seq.top)).second
  have p : Seq Γ (conj (mem 31 1) (query H 31 32)) := Seq.pair a.second q
  have b := ((h.second.inst 31 (by decide +kernel)).inst 32 (by decide +kernel)).mp p
  have k := ((((Seq.mp.liftTree restrictedCore).mp g).mp i.second).mp h.first.first.first).mp q
  have e : Seq Γ (ex 53 (conj (mem 53 3) (core 31 32 53))) := by
    apply Seq.obtainEx d _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have c : Seq (cut::Γ) cut := Seq.top
    exact Seq.witness 53 (Seq.pair c.first.second.first (k.weak.mp c))
  have f : Seq Γ (ex 52 (conj (mem 52 3) (core 31 32 52))) :=
    (Seq.mp.liftTree (Alpha.sound 64 (ex 53 (conj (mem 53 3) (core 31 32 53)))
      (ex 52 (conj (mem 52 3) (core 31 32 52))) (by decide +kernel))).mp e
  exact (Seq.witness 32 (Seq.pair b.first f)).intro.intro.intro.intro.intro.proof

def small : Rule (conj (conj OpenB.low OpenB.domainStage) (mem 31 1))
    (ex 32 (conj (mem 32 3) (ex 52 (conj (mem 52 3) (core 31 32 52))))) := by
  let Γ := [upper,hierarchy,base]
  have a : Seq Γ base := Seq.top.weak.weak
  have h : Seq Γ hierarchy := Seq.top.weak
  have i : Seq Γ upper := Seq.top
  have u : Seq Γ (imp (mem 31 1) (ex 37 (query H 31 37))) :=
    h.first.first.second.second.inst 31 (by decide +kernel)
  have v : Seq Γ (imp (mem 51 1) (ex 37 (query H 51 37))) :=
    h.first.first.second.second.inst 51 (by decide +kernel)
  have l : Seq Γ (ex 32 (query H 31 32)) := Alpha.convert (u.mp a.second) (by decide +kernel)
  have r : Seq Γ (ex 54 (query H 51 54)) := Alpha.convert (v.mp i.first) (by decide +kernel)
  have k := (((Seq.mp.liftTree assemble).mp a).mp h).mp i
  have z : Seq Γ answer := by
    apply Seq.obtainEx l _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx r.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact (k.weak.weak.mp Seq.top.weak).mp Seq.top
  have e : Seq [base] base := Seq.top
  have p := (Seq.mp.liftTree RankCut.derive).mp e.first
  have b := (Seq.mp.liftTree higher).mp e
  have w : Seq [base] answer := by
    apply Seq.obtainEx p _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx b.weak z (clearSlots (by decide +kernel)) (by decide +kernel)
  exact w.intro.proof

end LTF.UG1.Stage
