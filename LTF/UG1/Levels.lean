import LTF.U1.Boundary
import LTF.U1.Adjunction

/-! Restriction of one hierarchy to the successors of two indices.
The lookup at the endpoint survives restriction. For the rank equation
at any retained index, transitivity keeps every predecessor in the cut. -/
namespace LTF.UG1
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open RankRule (sub)
open OpenB (read)
open Junk (clearSlots)
set_option maxRecDepth 8192

namespace Levels

private def clean (f d : Nat) := all 36 (imp (mem 36 f)
  (ex 37 (ex 38 (conj (mem 37 d) (op 36 37 38)))))
private def hierarchy (a v d f : Nat) := conj (succAt a d)
  (conj (conj (clean f d) (Coordinate.total f d)) (conj (query f a v) (Endpoint.rule f)))
private def initial (a v : Nat) := ex 51 (ex 53 (hierarchy a v 51 53))

/-- A retained pair has its input in the cut, even when the lookup
was made without an input bound. -/
private def retainedPair : Rule Truncated.definition
    (imp (query 53 1 3) (conj (mem 1 51) (query 52 1 3))) := by
  let Γ := [query 53 1 3,Truncated.definition]
  let t := Tree.generalize 30 (Tree.generalize 31 (Tree.generalize 32
    (Tree.generalize 33 (Tree.generalize 34 Ordered.inject))))
  have k : Seq Γ (imp (op 16 37 38) (imp (op 16 1 3) (conj (eq 37 1) (eq 38 3)))) :=
    (((((Seq.mp.liftTree t).inst 16 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38
      (by decide +kernel)).inst 1 (by decide +kernel)).inst 3 (by decide +kernel)
  have d : Seq Γ Truncated.definition := Seq.top.weak
  have u : Seq Γ (iff (mem 16 53) (conj (mem 16 52) (Truncated.keep 16))) :=
    d.inst 16 (by decide +kernel)
  have z : Seq Γ (conj (mem 1 51) (query 52 1 3)) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let p := conj (mem 16 53) (op 16 1 3)
    have a : Seq (p::Γ) p := Seq.top
    have b := u.first.weak.mp a.first
    have q := Seq.witness 16 (Seq.pair b.first a.second)
    apply Seq.obtainEx b.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := Truncated.coordinate 16::ex 38 (Truncated.coordinate 16)::p::Γ
    have c : Seq Δ (Truncated.coordinate 16) := Seq.top
    have e := (k.weak.weak.weak.mp c.second).mp a.second.weak.weak
    exact Seq.pair (eqMove e.first c.first rfl) q.weak.weak
  exact z.intro.intro.proof

private def earlier (f : Nat) := conj (mem 2 1) (conj (query f 2 13) (sub 15 13))
private def test (f : Nat) := ex 2 (ex 13 (earlier f))

private def earlierEquivalence : Rule (conj (transitive 51) (conj (mem 1 51) Truncated.agrees))
    (iff (test 52) (test 53)) := by
  let p := conj (transitive 51) (conj (mem 1 51) Truncated.agrees)
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (imp (mem 2 51) (all 38 (iff (query 53 2 38) (query 52 2 38)))) :=
    h.second.second.inst 2 (by decide +kernel)
  have m : Seq [p] (imp (mem 2 1) (mem 2 51)) := (h.first.spec.mp h.second.first).spec
  have e : Seq [p] (imp (mem 2 1) (iff (query 53 2 13) (query 52 2 13))) := by
    apply Seq.intro
    exact (u.weak.mp (m.weak.mp Seq.top)).inst 13 (by decide +kernel)
  have a : Seq [test 52,p] (test 53) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have w : Seq [earlier 52,ex 13 (earlier 52),test 52,p] (earlier 52) := Seq.top
    have q := (e.weak.weak.weak.mp w.first).second.mp w.second.first
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair w.first (Seq.pair q w.second.second)))
  have b : Seq [test 53,p] (test 52) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have w : Seq [earlier 53,ex 13 (earlier 53),test 53,p] (earlier 53) := Seq.top
    have q := (e.weak.weak.weak.mp w.first).first.mp w.second.first
    exact Seq.witness 2 (Seq.witness 13 (Seq.pair w.first (Seq.pair q w.second.second)))
  exact (Seq.pair a.intro b.intro).intro.proof

def inheritRule : Rule (conj (transitive 51) (conj Truncated.definition
    (Endpoint.rule 52))) (Endpoint.rule 53) := by
  let p := conj (transitive 51) (conj Truncated.definition (Endpoint.rule 52))
  let Γ := [query 53 1 3,p]
  have h : Seq Γ p := Seq.top.weak
  have m := ((Seq.mp.liftTree retainedPair).mp h.second.first).mp Seq.top
  have a := (Seq.mp.liftTree Truncated.lookup).mp h.second.first
  have e := (Seq.mp.liftTree earlierEquivalence).mp (Seq.pair h.first (Seq.pair m.first a))
  have r := (h.second.second.spec.spec.mp m.second).spec
  have u := Seq.pair (Seq.intro (e.first.weak.mp (r.first.weak.mp Seq.top)))
    (Seq.intro (r.second.weak.mp (e.second.weak.mp Seq.top)))
  have v := Seq.gen 15 u (clearSlots (by decide +kernel))
  exact (Seq.gen 1 (Seq.gen 3 v.intro (clearSlots (by decide +kernel))) (clearSlots (by decide +kernel))).intro.proof

def successor : Tree (ex 51 (succAt 60 51)) := by
  have a : Seq [] (ex 51 (Junk.add 60 60 51)) :=
    Alpha.convert ((Seq.mp.liftTree Junk.adjoin).spec.inst 60 (by decide +kernel)) (by decide +kernel)
  let p := Junk.add 60 60 51
  have h : Seq [p] p := Seq.top
  have k : Seq [p] (conj (imp (mem 7 60) (mem 7 51))
      (imp (mem 7 51) (imp (neg (mem 7 60)) (eq 7 60)))) :=
    h.second.inst 7 (by decide +kernel)
  have r : Seq [p] (imp (imp (neg (mem 7 60)) (eq 7 60)) (mem 7 51)) := by
    let q := imp (neg (mem 7 60)) (eq 7 60)
    have n : Seq [neg (mem 7 51),q,p] (neg (mem 7 51)) := Seq.top
    have f : Seq [neg (mem 7 51),q,p] q := Seq.top.weak
    have e := f.mp (Seq.deny (k.first.weak.weak.weak.mp Seq.top) n.weak)
    exact Seq.intro (Seq.raa h.first.weak.weak (eqMove e n (by decide +kernel)))
  have s := Seq.gen 7 (Seq.pair k.second r) (clearSlots (by decide +kernel))
  exact (Stage.liftEx 51 s.intro.proof).mp a.proof

private def graph := conj (transitive 50) (conj (Coordinate.total 52 50) (Endpoint.rule 52))
private def point (i v : Nat) := conj (transitive i) (conj (mem i 50) (query 52 i v))

/-- Totality on the original domain includes all the indices of i+1. -/
private def onCut : Rule (conj graph (conj (mem 60 50) (succAt 60 51)))
    (Coordinate.total 52 51) := by
  let p := conj graph (conj (mem 60 50) (succAt 60 51))
  let Γ := [mem 36 51,p]
  have h : Seq Γ p := Seq.top.weak
  have s : Seq Γ (iff (mem 36 51) (imp (neg (mem 36 60)) (eq 36 60))) :=
    h.second.second.inst 36 (by decide +kernel)
  have t : Seq Γ (imp (mem 60 50) (all 2 (imp (mem 2 60) (mem 2 50)))) :=
    h.first.first.inst 60 (by decide +kernel)
  have w : Seq Γ (imp (mem 36 60) (mem 36 50)) := (t.mp h.second.first).inst 36 (by decide +kernel)
  have n : Seq (neg (mem 36 50)::Γ) (neg (mem 36 50)) := Seq.top
  have e := (s.first.mp Seq.top).weak.mp (Seq.deny (w.weak.weak.mp Seq.top) n.weak)
  have i : Seq Γ (mem 36 50) := Seq.raa h.second.first.weak (eqMove e n (by decide +kernel))
  exact (Seq.gen 36 (h.first.second.first.spec.mp i).intro (clearSlots (by decide +kernel))).intro.proof

private def transfer := Tree.generalize 30 (Tree.generalize RankRule.D SuccTrans.transfer)

private def restrictAt : Rule graph (imp (point 60 61) (initial 60 61)) := by
  let Γ := [Truncated.definition,succAt 60 51,point 60 61,graph]
  have g : Seq Γ graph := Seq.top.weak.weak.weak
  have b : Seq Γ (point 60 61) := Seq.top.weak.weak
  have s : Seq Γ (succAt 60 51) := Seq.top.weak
  have d : Seq Γ Truncated.definition := Seq.top
  have t : Seq Γ (imp (transitive 60) (imp (succAt 60 51)
      (conj (transitive 51) (mem 60 51)))) :=
    ((Seq.mp.liftTree transfer).inst 60 (by decide +kernel)).inst 51 (by decide +kernel)
  have m := (t.mp b.first).mp s
  have u := (Seq.mp.liftTree onCut).mp (Seq.pair g (Seq.pair b.second.first s))
  have a := (Seq.mp.liftTree Truncated.lookup).mp d
  have f := ((Seq.mp.liftTree TruncatedMap.preserves).mp a).mp u
  have c : Seq Γ Truncated.clean := by
    have w : Seq Γ (iff (mem 36 53) (conj (mem 36 52) (Truncated.keep 36))) :=
      d.inst 36 (by decide +kernel)
    exact Seq.gen 36 (Seq.intro (w.first.weak.mp Seq.top).second) (clearSlots (by decide +kernel))
  have i : Seq Γ (imp (mem 60 51) (all 38 (iff (query 53 60 38) (query 52 60 38)))) :=
    a.inst 60 (by decide +kernel)
  have j : Seq Γ (iff (query 53 60 61) (query 52 60 61)) := (i.mp m.second).inst 61 (by decide +kernel)
  have r := (Seq.mp.liftTree inheritRule).mp (Seq.pair m.first (Seq.pair d g.second.second))
  have v : Seq Γ (hierarchy 60 61 51 53) :=
    Seq.pair s (Seq.pair (Seq.pair c f) (Seq.pair (j.second.mp b.second.second) r))
  have z : Seq [point 60 61,graph] (initial 60 61) := by
    apply Seq.obtainEx (Seq.mp.liftTree successor) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree Truncated.separate) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 51 (Seq.witness 53 v)
  exact z.intro.intro.proof

private def restrictBoth := Tree.generalize 60 (Tree.generalize 61 restrictAt)

private def rise (i x j y : Nat) :=
  imp (Endpoint.rule 52) (imp (query 52 j y) (imp (query 52 i x) (imp (mem i j) (mem x y))))

private def increase : Tree (all 60 (all 61 (all 1 (all 3 (rise 60 61 1 3))))) := by
  let Γ := [mem 60 1,query 52 60 61,query 52 1 3,Endpoint.rule 52]
  have h : Seq Γ (Endpoint.rule 52) := Seq.top.weak.weak.weak
  have q : Seq Γ (query 52 60 61) := Seq.top.weak
  let p := fun i b => conj (mem i 1) (conj (query 52 i b) (sub 61 b))
  have r : Seq Γ (iff (mem 61 3) (ex 2 (ex 13 (p 2 13)))) :=
    (h.spec.spec.mp Seq.top.weak.weak).inst 61 (by decide +kernel)
  have s : Seq Γ (sub 61 61) := Seq.gen 16 (Seq.self _) (clearSlots (by decide +kernel))
  have a : Seq Γ (ex 13 (p 60 13)) := by
    let n := all 13 (neg (p 60 13))
    have w : Seq (n::Γ) n := Seq.top
    have v : Seq Γ (p 60 61) := Seq.pair Seq.top (Seq.pair q s)
    exact Seq.deny v.weak (w.inst 61 (by decide +kernel))
  have b : Seq Γ (ex 2 (ex 13 (p 2 13))) := by
    let n := all 2 (neg (ex 13 (p 2 13)))
    have w : Seq (n::Γ) n := Seq.top
    exact Seq.deny a.weak (w.inst 60 (by decide +kernel))
  exact Tree.generalize 60 (Tree.generalize 61 (Tree.generalize 1 (Tree.generalize 3
    (r.second.mp b).intro.intro.intro.intro.proof)))

private def topStage := read (B.EmbeddingFormula.rankStage (82 : Fin 100) 84)
private def firstStage := read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30)
private def secondStage := read (B.EmbeddingFormula.rankStage (90 : Fin 100) 91)

private def inputs := conj (transitive 82) (conj (mem 90 82) (conj (mem 27 90)
  (conj (transitive 27) (transitive 90))))
private def source := hierarchy 82 84 50 52
private def ready := conj graph (conj (query 52 82 84)
  (conj (mem 27 50) (mem 90 50)))

private def prepare : Rule inputs (imp source ready) := by
  let Γ := [source,inputs]
  have h : Seq Γ inputs := Seq.top.weak
  have u : Seq Γ source := Seq.top
  have t : Seq Γ (imp (transitive 82) (imp (succAt 82 50)
      (conj (transitive 50) (mem 82 50)))) :=
    ((Seq.mp.liftTree transfer).inst 82 (by decide +kernel)).inst 50 (by decide +kernel)
  have b := (t.mp h.first).mp u.first
  have a : Seq Γ (imp (mem 82 50) (all 2 (imp (mem 2 82) (mem 2 50)))) :=
    b.first.inst 82 (by decide +kernel)
  have f : Seq Γ (imp (mem 90 82) (mem 90 50)) := (a.mp b.second).inst 90 (by decide +kernel)
  have c : Seq Γ (imp (mem 90 50) (all 2 (imp (mem 2 90) (mem 2 50)))) :=
    b.first.inst 90 (by decide +kernel)
  have y := f.mp h.second.first
  have w : Seq Γ (imp (mem 27 90) (mem 27 50)) := (c.mp y).inst 27 (by decide +kernel)
  have g : Seq Γ graph := Seq.pair b.first (Seq.pair u.second.first.second u.second.second.second)
  exact (Seq.pair g (Seq.pair u.second.second.first
    (Seq.pair (w.mp h.second.second.first) y))).intro.intro.proof

private def assemble : Rule inputs (imp ready (imp (query 52 27 30)
    (imp (query 52 90 91) levels))) := by
  let Γ := [query 52 90 91,query 52 27 30,ready,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have g : Seq Γ ready := Seq.top.weak.weak
  have a : Seq Γ (query 52 27 30) := Seq.top.weak
  have b : Seq Γ (query 52 90 91) := Seq.top
  have e : Seq Γ (imp graph (imp (point 27 30) (initial 27 30))) :=
    ((Seq.mp.liftTree restrictBoth).inst 27 (by decide +kernel)).inst 30 (by decide +kernel)
  have f : Seq Γ (imp graph (imp (point 90 91) (initial 90 91))) :=
    ((Seq.mp.liftTree restrictBoth).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)
  have i := h.second.second.second
  have j := g.second.second
  have x := (e.mp g.first).mp (Seq.pair i.first (Seq.pair j.first a))
  have y := (f.mp g.first).mp (Seq.pair i.second (Seq.pair j.second b))
  have u : Seq Γ (rise 27 30 90 91) :=
    ((((Seq.mp.liftTree increase).inst 27 (by decide +kernel)).inst 30 (by decide +kernel)).inst 90
      (by decide +kernel)).inst 91 (by decide +kernel)
  have v : Seq Γ (rise 90 91 82 84) :=
    ((((Seq.mp.liftTree increase).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)).inst 82
      (by decide +kernel)).inst 84 (by decide +kernel)
  have m := (((u.mp g.first.second.second).mp b).mp a).mp h.second.second.first
  have n := (((v.mp g.first.second.second).mp g.second.first).mp b).mp h.second.first
  have l := (Seq.mp.liftTree (Alpha.sound 64 (initial 27 30) firstStage (by decide +kernel))).mp x
  have r := (Seq.mp.liftTree (Alpha.sound 64 (initial 90 91) secondStage (by decide +kernel))).mp y
  exact (Seq.pair l (Seq.pair r (Seq.pair m n))).intro.intro.intro.intro.proof

private def choose : Rule inputs (imp topStage (Height.block [30,91] levels)) := by
  let Γ := [source,ex 52 source,topStage,inputs]
  have h : Seq Γ inputs := Seq.top.weak.weak.weak
  have g := ((Seq.mp.liftTree prepare).mp h).mp (Seq.top : Seq Γ source)
  let value := fun i => conj (query 52 i 37) (all 38 (imp (query 52 i 38) (eq 37 38)))
  have a : Seq Γ (imp (mem 27 50) (ex 37 (value 27))) :=
    g.first.second.first.inst 27 (by decide +kernel)
  have b : Seq Γ (imp (mem 90 50) (ex 37 (value 90))) :=
    g.first.second.first.inst 90 (by decide +kernel)
  have x : Seq Γ (ex 37 (query 52 27 37)) := by
    apply Seq.obtainEx (a.mp g.second.second.first) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 Seq.top.first
  have y : Seq Γ (ex 37 (query 52 90 37)) := by
    apply Seq.obtainEx (b.mp g.second.second.second) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 37 Seq.top.first
  have l : Seq Γ (ex 30 (query 52 27 30)) := Alpha.convert x (by decide +kernel)
  have r : Seq Γ (ex 91 (query 52 90 91)) := Alpha.convert y (by decide +kernel)
  have k := ((Seq.mp.liftTree assemble).mp h).mp g
  have localLevels : Seq Γ (Height.block [30,91] levels) := by
    apply Seq.obtainEx l _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx r.weak _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 30 (Seq.witness 91 ((k.weak.weak.mp Seq.top.weak).mp Seq.top))
  have t : Seq [topStage,inputs] (ex 50 (ex 52 source)) :=
    (Seq.mp.liftTree (Alpha.sound 64 topStage (ex 50 (ex 52 source)) (by decide +kernel))).mp Seq.top
  have z : Seq [topStage,inputs] (Height.block [30,91] levels) := by
    apply Seq.obtainEx t _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact Seq.obtainEx Seq.top localLevels (clearSlots (by decide +kernel)) (by decide +kernel)
  exact z.intro.intro.proof

private def extract : Rule (conj seed limits) (Height.block [30,91] levels) := by
  let Γ := [conj seed limits]
  have h : Seq Γ (conj seed limits) := Seq.top
  have r : Seq Γ ranks := h.first.second.first
  have c : Seq Γ chain := h.first.second.second.second.first
  have l : Seq Γ last := h.first.second.second.second.second
  have w : Seq Γ (all 36 (all 37 (imp (query 87 36 37) (mem 37 82)))) :=
    Alpha.convert c.first.second (by decide +kernel)
  have u : Seq Γ (imp (query 87 81 90) (mem 90 82)) :=
    (w.inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  let t := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have e : Seq Γ (iff (query 87 81 90) (Descent.edge 87 81 90)) :=
    (((Seq.mp.liftTree t).inst 87 (by decide +kernel)).inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have m := u.mp (e.second.mp l.second.second.first)
  have a : Seq Γ (transitive 82) := Alpha.convert r.first.first.first (by decide +kernel)
  have b : Seq Γ (transitive 27) := Alpha.convert h.second.first.first.first (by decide +kernel)
  have d : Seq Γ (transitive 90) := Alpha.convert h.second.second.second.first.first (by decide +kernel)
  have i : Seq Γ inputs := Seq.pair a
    (Seq.pair m (Seq.pair l.second.second.second.second.first (Seq.pair b d)))
  exact (((Seq.mp.liftTree choose).mp i).mp r.second.second.second.second.first).intro.proof

end Levels

/-- Both endpoint stages and both strict inclusions come from the
hierarchy of the given source level. -/
def levelsAt : Rule (conj seed limits) (Height.block [30,91] layered) := by
  let p := conj seed limits
  have h : Seq [p] p := Seq.top
  have a : Seq [levels,p] layered :=
    Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
  have b := Seq.witness 30 (Seq.witness 91 a)
  have d := (Height.unpack [30,91] b (by decide +kernel)).intro
  exact (d.mp ((Seq.mp.liftTree Levels.extract).mp h)).intro.proof

end LTF.UG1
