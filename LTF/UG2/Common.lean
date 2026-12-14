import LTF.UG2.PrefixStage
import LTF.UG2.Square

/-! G17c. A doubleton of two query inputs in D lies in an earlier
power. Both inputs therefore belong to one level. The level supplies
the exact certificate in Geometry.layer without using either unit law. -/
namespace LTF.UG2.Common
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer)
open Height (D inSquare tests)
open RankRule (H sub)
open EntryCanon (query)
open Relation (fresh)
open PrefixStage (raw chosen)

set_option maxRecDepth 8192

def joint := conj (ex 128 (layer 128 121)) (conj (mem 121 D) (inSquare 121))

private def container := conj (Restriction.unordered 38 15 16 39) (mem 38 D)
private def large := conj (raw H) (query H 27 D)

private def hierarchy : Rule (conj OpenB.low OpenB.domainStage) (ex H (RankCut.graph H)) :=
  LTF.U1.cut RankCut.derive (Stage.liftEx H project)

private def atLevel : Rule layered (ex H large) := by
  have d : Seq [layered] layered := Seq.top
  have t : Seq [layered] (Endpoint.trans 27) :=
    Alpha.convert d.second.first.first.first.first (by decide +kernel)
  have f : Seq [layered] (LimitPair.down.change 30 27) :=
    Alpha.convert d.second.first.first.first.second.first (by decide +kernel)
  let p := ((RankCut.graph H).change 1 27).change 3 D
  have e : Seq [layered] (imp Square.rankData (ex H p)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 hierarchy))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have a := e.mp ((Seq.mp.liftTree Square.fromLayered).mp d)
  have h : Seq [p,layered] p := Seq.top
  have u : Seq [p,layered] large := Seq.pair (Seq.pair t.weak
    (Seq.pair f.weak (Seq.pair h.first.first h.second))) h.first.second.first
  exact (Seq.obtainEx a (Seq.witness H u) (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

private def two : Rule layered (tests D (ex 38 container)) := by
  let p := (RankPair.input.change 30 27).change 31 D
  have h : Seq [layered] (ex H Square.readyRank) := ⟨Square.ranksAt⟩
  have e : Seq [Square.readyRank,layered] (imp p (RankPair.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPair.derive))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have d : Seq [Square.readyRank,layered] Square.readyRank := Seq.top
  have x : Seq [Square.readyRank,layered] (tests D (ex 38 container)) :=
    Alpha.convert (e.mp d.first) (by decide +kernel)
  exact (Seq.obtainEx h x (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

private def hit := RankPair.earlier 27 38 128 121
private def ctx := [hit,container,large]

private def members : Seq ctx (inSquare 121) := by
  have b : Seq ctx hit := Seq.top
  have d : Seq ctx container := Seq.top.weak
  have l : Seq ctx (iff (mem 15 38) (imp (neg (eq 15 15)) (eq 15 16))) :=
    d.first.inst 15 (by decide +kernel)
  have r : Seq ctx (iff (mem 16 38) (imp (neg (eq 16 15)) (eq 16 16))) :=
    d.first.inst 16 (by decide +kernel)
  have x := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 15)) Seq.top))
  have y := r.second.mp (Seq.intro (Seq.ax (.refl 16)))
  have u : Seq ctx (imp (mem 15 38) (mem 15 121)) :=
    b.second.second.inst 15 (by decide +kernel)
  exact Seq.pair (u.mp x) (b.second.second.spec.mp y)

private def topRule : Seq [container,large] (RankPair.rule 27 D) := by
  have s : Seq [container,large] large := Seq.top.weak
  have h : Seq [container,large] (imp (query H 27 D) (RankPair.rule 27 D)) :=
    (s.first.second.second.first.inst 27 (by decide +kernel)).inst D (by decide +kernel)
  exact h.mp s.second

private def inside : Seq ctx (mem 121 D) := by
  have r : Seq ctx hit := Seq.top
  have p : Seq ctx (iff (mem 121 D) (RankPair.test 27 121)) :=
    topRule.weak.inst 121 (by decide +kernel)
  have s : Seq ctx (sub 121 121) :=
    Seq.mp.liftTree (.generalize 16 (Seq.self (Γ := []) (mem 16 121)).proof)
  have a : Seq ctx (ex 13 (RankPair.earlier 27 121 128 13)) := by
    let n := all 13 (neg (RankPair.earlier 27 121 128 13))
    have h : Seq (n::ctx) n := Seq.top
    exact Seq.deny (Seq.pair r.first (Seq.pair r.second.first s)).weak (h.inst 121 (by decide +kernel))
  let m := all 2 (neg (ex 13 (RankPair.earlier 27 121 2 13)))
  have v : Seq (m::ctx) m := Seq.top
  exact p.second.mp (Seq.deny a.weak (v.inst 128 (by decide +kernel)))

private def useHit : Seq ctx (ex 121 joint) := by
  have r : Seq ctx hit := Seq.top
  have b : Seq ctx large := Seq.top.weak.weak
  have k : Seq ctx (imp (conj (raw H) (chosen H)) (layer 128 121)) :=
    (Seq.mp.liftTree (.generalize 52 PrefixStage.certify)).inst H (by decide +kernel)
  have t := k.mp (Seq.pair b.first (Seq.pair r.first r.second.first))
  exact Seq.witness 121 (Seq.pair (Seq.witness 128 t) (Seq.pair inside members))

private def selectLayer : Rule large (imp container (ex 121 joint)) := by
  have r : Seq [container,large] (iff (mem 38 D) (RankPair.test 27 38)) :=
    topRule.inst 38 (by decide +kernel)
  have w : Seq [container,large] (ex 128 (ex 121 hit)) :=
    Alpha.convert (r.first.mp Seq.top.second) (by decide +kernel)
  exact ((Height.unpack [128,121] useHit (by decide +kernel)).intro.mp w).intro.intro.proof

def common : Rule layered (tests D (ex 121 joint)) := by
  have h : Seq [inSquare D,layered] layered := Seq.top.weak
  have c := ((Seq.mp.liftTree two).mp h).spec.spec.mp Seq.top
  have a := (Seq.mp.liftTree atLevel).mp h
  have v : Seq [inSquare D,layered] (ex 121 joint) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    have m : Seq [large,inSquare D,layered] large := Seq.top
    have k := (Seq.mp.liftTree selectLayer).mp m
    apply Seq.obtainEx c.weak _ (fresh (by decide +kernel)) (by decide +kernel)
    exact k.weak.mp Seq.top
  exact (Seq.gen 15 (Seq.gen 16 v.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Common
