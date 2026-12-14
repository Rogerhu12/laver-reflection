import LTF.UG2.Common
import LTF.UG2.NestedLevels

/-! G18. Choose one lower level containing every ordered pair from a
given layer and every trace cut at that layer. Take three successive
power bounds in D, then cover the last two by a common transitive
level. No parameters of the later query occur in the choice. -/
namespace LTF.UG2.Envelope
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer piece)
open Height (tests D inSquare pairAt cell)
open PairEnvelope (cover)
open RankRule (sub)
open Bounds (fresh)
set_option maxRecDepth 8192

def bound := conj (ex 128 (layer 128 61))
  (conj (mem 60 61) (conj (tests 60 (all 79 (imp (Lift.ordered 79 15 16) (mem 79 61))))
    (all 82 (all 83 (imp (piece 82 60 83) (mem 83 61))))))

def closure : Rule layered (tests D (all 79 (imp (Lift.ordered 79 15 16) (mem 79 D)))) := by
  have h : Seq [layered] (tests D (all 123 (imp (Lift.ordered 123 15 16) (mem 123 D)))) :=
    ⟨Square.orderedMem⟩
  have t : Seq [layered] (tests D (all 79 (imp (Lift.ordered 79 15 16) (mem 79 D)))) :=
    Alpha.convert h (by decide +kernel)
  exact t.intro.proof

private def over (u v : Nat) := conj (mem v D) (cover u v)
private def data := conj (over 60 71) (conj (over 71 72) (over 72 73))
private def high := conj (ex 128 (layer 128 61)) (conj (mem 72 61) (mem 73 61))
private def localData := conj data (conj high (Endpoint.trans 61))

private def power : Rule layered (RankPower.result.change 31 D) := by
  have h : Seq [layered] (ex RankRule.H Square.readyRank) := ⟨Square.ranksAt⟩
  have a : Seq [Square.readyRank,layered] Square.readyRank := Seq.top
  have p : Seq [Square.readyRank,layered] (imp ((RankPair.input.change 30 27).change 31 D)
      (RankPower.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPower.derive))).inst
      27 (by decide +kernel)).inst D (by decide +kernel)
  exact (Seq.obtainEx h (p.mp a.first) (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

private def supply : Rule layered (imp (mem 60 D) (ex 71 (ex 72 (ex 73 data)))) := by
  let Γ := [mem 60 D,layered]
  have h : Seq Γ layered := Seq.top.weak
  have p := (Seq.mp.liftTree power).mp h
  have a : Seq Γ (ex 71 (over 60 71)) := Alpha.convert (p.spec.mp Seq.top) (by decide +kernel)
  have b : Seq Γ (imp (mem 71 D) (ex 72 (over 71 72))) :=
    Alpha.convert (p.inst 71 (by decide +kernel)) (by decide +kernel)
  have c : Seq Γ (imp (mem 72 D) (ex 73 (over 72 73))) :=
    Alpha.convert (p.inst 72 (by decide +kernel)) (by decide +kernel)
  have z : Seq Γ (ex 71 (ex 72 (ex 73 data))) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (b.weak.mp Seq.top.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (c.weak.weak.mp Seq.top.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 71 (Seq.witness 72 (Seq.witness 73
      (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))
  exact z.intro.intro.proof

private def pairs : Rule data (imp (inSquare 60) (imp (pairAt 79) (mem 79 72))) := by
  let Γ := [pairAt 79,inSquare 60,data]
  have h : Seq Γ data := Seq.top.weak.weak
  have b : Seq Γ (imp (conj (cover 60 71) (cover 71 72))
      (imp (inSquare 60) (imp (Ordered.op 79 15 16) (mem 79 72)))) :=
    (((((Seq.mp.liftTree (.generalize 61 (.generalize 62 (.generalize 34
      (.generalize 37 (.generalize 38 PairEnvelope.boundPair)))))).inst 71 (by decide +kernel)).inst
      72 (by decide +kernel)).inst 79 (by decide +kernel)).inst 15 (by decide +kernel)).inst 16 (by decide +kernel)
  have k : Seq Γ (imp (pairAt 79) (Ordered.op 79 15 16)) :=
    (Seq.mp.liftTree (.generalize 13 Bounds.canonical)).inst 79 (by decide +kernel)
  have z := ((b.mp (Seq.pair h.first.second h.second.first.second)).mp Seq.top.weak).mp
    (k.mp Seq.top)
  exact z.intro.intro.intro.proof

private def pieces : Rule data (imp (piece 82 60 83) (mem 83 73)) := by
  let Γ := [piece 82 60 83,data]
  have h : Seq Γ (piece 82 60 83) := Seq.top
  have d : Seq Γ data := Seq.top.weak
  have s : Seq Γ (imp (mem 79 83) (Height.keep 79)) := h.first.inst 79 (by decide +kernel)
  have a : Seq (mem 79 83::Γ) (mem 79 72) := by
    apply Seq.obtainEx (s.weak.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let q := conj (inSquare D) (pairAt 79)
    let Δ := q::ex 16 q::mem 79 83::Γ
    have w : Seq Δ q := Seq.top
    have i : Seq Δ (cell 83) := by
      let n := all 7 (neg (conj (mem 7 83) (pairAt 7)))
      have t : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair (Seq.top.weak.weak : Seq Δ (mem 79 83)) w.second).weak
        (t.inst 79 (by decide +kernel))
    have u := ((h.second.spec.spec.weak.weak.weak.mp w.first).first.mp i).first
    exact (((Seq.mp.liftTree pairs).mp d.weak.weak.weak).mp u).mp w.second
  have l : Seq Γ (sub 83 72) := Alpha.convert (Seq.gen 79 a.intro (fresh (by decide +kernel))) (by decide +kernel)
  have m : Seq Γ (imp (sub 83 72) (mem 83 73)) := d.second.second.second.inst 83 (by decide +kernel)
  exact (m.mp l).intro.intro.proof

private def enclose : Rule localData bound := by
  have h : Seq [localData] localData := Seq.top
  have t := h.second.second
  have a : Seq [localData] (imp (mem 72 61) (all 41 (imp (mem 41 72) (mem 41 61)))) :=
    t.inst 72 (by decide +kernel)
  have b : Seq [localData] (imp (mem 73 61) (all 41 (imp (mem 41 73) (mem 41 61)))) :=
    t.inst 73 (by decide +kernel)
  have c : Seq [localData] (imp (mem 79 72) (mem 79 61)) :=
    (a.mp h.second.first.second.first).inst 79 (by decide +kernel)
  have e : Seq [localData] (imp (mem 83 73) (mem 83 61)) :=
    (b.mp h.second.first.second.second).inst 83 (by decide +kernel)
  have r := (Seq.mp.liftTree pairs).mp h.first
  have z := (Seq.mp.liftTree pieces).mp h.first
  have x : Seq [localData] (tests 60 (all 79 (imp (pairAt 79) (mem 79 61)))) := by
    apply Seq.gen 15 _ (fresh (by decide +kernel))
    apply Seq.gen 16 _ (fresh (by decide +kernel))
    apply Seq.intro
    apply Seq.gen 79 _ (fresh (by decide +kernel))
    exact Seq.intro (c.weak.weak.mp ((r.weak.weak.mp Seq.top.weak).mp Seq.top))
  have y := Seq.gen 82 (Seq.gen 83 (Seq.intro (e.weak.mp (z.weak.mp Seq.top)))
    (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have w : Seq [localData] (imp (sub 60 60) (mem 60 71)) :=
    h.first.first.second.inst 60 (by decide +kernel)
  have v : Seq [localData] (imp (sub 71 71) (mem 71 72)) :=
    h.first.second.first.second.inst 71 (by decide +kernel)
  have w' := w.mp (Seq.gen 16 (Seq.self _) (fresh (by decide +kernel)))
  have v' := v.mp (Seq.gen 16 (Seq.self _) (fresh (by decide +kernel)))
  have l : Seq [localData] (imp (mem 71 72) (mem 71 61)) :=
    (a.mp h.second.first.second.first).inst 71 (by decide +kernel)
  have m : Seq [localData] (imp (mem 71 61) (all 41 (imp (mem 41 71) (mem 41 61)))) :=
    t.inst 71 (by decide +kernel)
  have q : Seq [localData] (imp (mem 60 71) (mem 60 61)) :=
    (m.mp (l.mp v')).inst 60 (by decide +kernel)
  exact (Seq.pair h.second.first.first (Seq.pair (q.mp w') (Seq.pair x y))).intro.proof

private def shared : Rule layered (imp data (ex 61 bound)) := by
  let Γ := [data,layered]
  have d : Seq Γ data := Seq.top
  have h : Seq Γ layered := Seq.top.weak
  let joint := conj (ex 128 (layer 128 121))
    (conj (mem 121 D) (conj (mem 72 121) (mem 73 121)))
  have x : Seq Γ (imp (conj (mem 72 D) (mem 73 D)) (ex 121 joint)) :=
    (((Seq.mp.liftTree Common.common).mp h).inst 72 (by decide +kernel)).inst 73 (by decide +kernel)
  have t := ((Seq.mp.liftTree Square.layerFacts).mp h).spec.spec
  have a : Seq Γ (ex 61 bound) := by
    apply Seq.obtainEx (x.mp (Seq.pair d.second.first.first d.second.second.first))
      _ (fresh (by decide +kernel)) (by decide +kernel)
    have w : Seq (joint::Γ) joint := Seq.top
    have f : Seq (joint::Γ) (Endpoint.trans 121) := by
      apply Seq.obtainEx w.first _ (fresh (by decide +kernel)) (by decide +kernel)
      exact (t.weak.weak.mp Seq.top).second
    let big := conj (ex 128 (layer 128 121)) (conj (mem 72 121) (mem 73 121))
    have k : Seq (joint::Γ) (imp (conj data (conj big (Endpoint.trans 121)))
        (bound.change 61 121)) := (Seq.mp.liftTree (.generalize 61 enclose)).inst 121 (by decide +kernel)
    have u := k.mp (Seq.pair d.weak (Seq.pair (Seq.pair w.first w.second.second) f))
    let n := all 61 (neg bound)
    have g : Seq (n::joint::Γ) n := Seq.top
    exact Seq.deny u.weak (g.inst 121 (by decide +kernel))
  exact a.intro.intro.proof

def build : Rule layered (all 60 (imp (ex 128 (layer 128 60)) (ex 61 bound))) := by
  let Γ := [ex 128 (layer 128 60),layered]
  have h : Seq Γ layered := Seq.top.weak
  have i : Seq Γ (imp (ex 128 (layer 128 60)) (mem 60 D)) :=
    ((Seq.mp.liftTree NestedLevels.levelsInside).mp h).inst 60 (by decide +kernel)
  have a := ((Seq.mp.liftTree supply).mp h).mp (i.mp Seq.top)
  have z : Seq (data::Γ) (ex 61 bound) :=
    ((Seq.mp.liftTree shared).mp h.weak).mp Seq.top
  have u := (Height.unpack [71,72,73] z (by decide +kernel)).intro.mp a
  exact (Seq.gen 60 u.intro (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Envelope
