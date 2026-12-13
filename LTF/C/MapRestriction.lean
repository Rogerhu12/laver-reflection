import LTF.C.GuardedGeometry

/-! Restrict the full map to D. Transitivity is used twice to pass
from D ∈ 91 ∈ 84 to the original domain for each argument. -/
namespace LTF.C.Hilbert.C2.Geometry.MapRestriction
open LTF Formula
open EntryCanon (query)
open Descent (edge)
open Height (D)
open Ordered (op)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def graph (f d : Nat) := conj (all 36 (imp (mem 36 f)
  (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38)))))) (Coordinate.total f d)
private def lookup (d f : Nat) := all 37 (imp (mem 37 d)
  (all 38 (iff (query 53 37 38) (query f 37 38))))
private def cut (d f : Nat) := conj (graph 53 d) (lookup d f)

private def generic : Tree (imp (Coordinate.total 52 51) (ex 53 (cut 51 52))) := by
  let Γ := [Truncated.definition,Coordinate.total 52 51]
  have d : Seq Γ Truncated.definition := Seq.top
  have a := (Seq.mp.liftTree Truncated.lookup).mp d
  have t := ((Seq.mp.liftTree TruncatedMap.preserves).mp a).mp Seq.top.weak
  have c : Seq Γ Truncated.clean := by
    apply Seq.gen 36 _ (fresh (by decide))
    apply Seq.intro
    have i : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) :=
      d.inst 36 (by decide)
    exact (i.first.weak.mp Seq.top).second
  have z : Seq Γ (cut 51 52) := Seq.pair (Seq.pair c t) a
  have e : Seq [Coordinate.total 52 51] (ex 53 (cut 51 52)) :=
    Seq.obtainEx (Seq.mp.liftTree Truncated.separate) (Seq.witness 53 z)
      (fresh (by decide)) (by decide)
  exact e.intro.proof

private def toEdges : Rule (lookup D 86) RestrictedPoints.mapAt := by
  let Γ := [mem 94 D,lookup D 86]
  have k : Seq Γ (lookup D 86) := Seq.top.weak
  have a : Seq Γ (imp (mem 94 D) (all 38 (iff (query 53 94 38) (query 86 94 38)))) :=
    k.inst 94 (by decide)
  have b : Seq Γ (iff (query 53 94 96) (query 86 94 96)) :=
    (a.mp Seq.top).inst 96 (by decide)
  let c := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have x : Seq Γ (iff (query 53 94 96) (edge 53 94 96)) :=
    (((Seq.mp.liftTree c).inst 53 (by decide)).inst 94 (by decide)).inst 96 (by decide)
  have y : Seq Γ (iff (query 86 94 96) (edge 86 94 96)) :=
    (((Seq.mp.liftTree c).inst 86 (by decide)).inst 94 (by decide)).inst 96 (by decide)
  have e := Seq.pair
    (Seq.intro (y.first.weak.mp (b.first.weak.mp (x.second.weak.mp Seq.top))))
    (Seq.intro (x.first.weak.mp (b.second.weak.mp (y.second.weak.mp Seq.top))))
  have z := Seq.gen 96 e (fresh (by decide))
  exact (Seq.gen 94 z.intro (fresh (by decide))).intro.proof

private def convert : Rule (cut D 86) restricts := by
  have h : Seq [cut D 86] (cut D 86) := Seq.top
  let f := OpenB.read (B.EmbeddingFormula.functionOn (53 : Fin 100) 30)
  have g : Seq [cut D 86] f :=
    (Seq.mp.liftTree (Alpha.sound 64 (graph 53 D) f (by decide +kernel))).mp h.first
  exact (Seq.pair g ((Seq.mp.liftTree toEdges).mp h.second)).intro.proof

def fromTotal : Rule (Coordinate.total 86 D) (ex 53 restricts) := by
  let u := Tree.generalize 51 (Tree.generalize 52 generic)
  have h : Seq [Coordinate.total 86 D] (imp (Coordinate.total 86 D) (ex 53 (cut D 86))) :=
    ((Seq.mp.liftTree u).inst D (by decide)).inst 86 (by decide)
  exact ((Seq.mp.liftTree (Stage.liftEx 53 convert)).mp (h.mp Seq.top)).intro.proof

private def outer := conj (OpenB.read (B.EmbeddingFormula.limit (82 : Fin 100)))
  (OpenB.read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84))

private def trans : Rule outer (Endpoint.trans 84) := by
  have h : Seq [outer] outer := Seq.top
  let l := OpenB.low.change 1 82
  let v := (OpenB.domainStage.change 1 82).change 3 84
  have a : Seq [outer] l := Alpha.convert h.first (by decide +kernel)
  have b : Seq [outer] v := (Seq.mp.liftTree (Alpha.sound 64
    (OpenB.read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84)) v (by decide +kernel))).mp h.second
  let g := Tree.generalize 1 (Tree.generalize 3 OpenB.transitiveDomain)
  have u : Seq [outer] (imp (conj l v) (Endpoint.trans 84)) :=
    ((Seq.mp.liftTree g).inst 82 (by decide +kernel)).inst 84 (by decide +kernel)
  exact (u.mp (Seq.pair a b)).intro.proof

private def shrink : Tree (imp (Endpoint.trans 84) (imp (conj (mem D 91) (mem 91 84))
    (imp (Coordinate.total 86 84) (Coordinate.total 86 D)))) := by
  let m := conj (mem D 91) (mem 91 84)
  let Γ := [Coordinate.total 86 84,m,Endpoint.trans 84]
  have h : Seq Γ (Endpoint.trans 84) := Seq.top.weak.weak
  have k : Seq Γ m := Seq.top.weak
  have t : Seq Γ (Coordinate.total 86 84) := Seq.top
  have q : Seq Γ (imp (mem 91 84) (all 41 (imp (mem 41 91) (mem 41 84)))) :=
    h.inst 91 (by decide)
  have r : Seq Γ (imp (mem D 91) (mem D 84)) := (q.mp k.second).inst D (by decide)
  have s : Seq Γ (imp (mem D 84) (all 41 (imp (mem 41 D) (mem 41 84)))) :=
    h.inst D (by decide)
  have u : Seq Γ (imp (mem 36 D) (mem 36 84)) := (s.mp (r.mp k.first)).inst 36 (by decide)
  have z := Seq.intro (t.spec.weak.mp (u.weak.mp Seq.top))
  exact (Seq.gen 36 z (fresh (by decide))).intro.intro.intro.proof

def build : Rule layered (ex 53 restricts) := by
  have h : Seq [layered] layered := Seq.top
  have r : Seq [layered] ranks := h.first.second.first
  have a : Seq [layered] outer := Seq.pair r.first r.second.second.second.second.first
  have t : Seq [layered] (Coordinate.total 86 84) :=
    Alpha.convert h.first.second.second.first.first.first.second (by decide +kernel)
  have u := (Seq.mp.liftTree trans).mp a
  have v := (((Seq.mp.liftTree shrink).mp u).mp h.second.second.second.second).mp t
  exact ((Seq.mp.liftTree fromTotal).mp v).intro.proof

#print axioms build
end LTF.C.Hilbert.C2.Geometry.MapRestriction
