import LTF.U1.Geometry

/-! Rank and pair lemmas adapted from integration/UG3, LTF/UG3/Square.lean.
Kept local so the first unit law does not depend on column construction. -/
namespace LTF.UG2.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (tests inSquare pairAt D)
open Descent (edge)
open OpenB (low domainStage)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def rankData := ((conj low domainStage).change 1 27).change 3 D

def fromLayered : Rule layered rankData := by
  have h : Seq [layered] layered := Seq.top
  let src := conj (OpenB.read (B.EmbeddingFormula.limit (27 : Fin 100)))
    (OpenB.read (B.EmbeddingFormula.rankStage (27 : Fin 100) 30))
  have x : Seq [layered] src := Seq.pair h.second.first.first h.second.second.first
  exact ((Seq.mp.liftTree (Alpha.sound 64 src rankData (by decide +kernel))).mp x).intro.proof

def rankInput : Rule (conj low domainStage)
    (ex RankRule.H ((RankCover.input.change 30 1).change 31 3)) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide +kernel)
  have d : Seq [p] (LimitPair.down.change 30 1) :=
    Alpha.convert h.first.first.second.first (by decide +kernel)
  have l : Seq [p] (LimitPair.linear.change 30 1) :=
    Alpha.convert h.first.first.second.second (by decide +kernel)
  have s : Seq [p] (LimitPair.step.change 30 1) :=
    Alpha.convert h.first.second.second (by decide +kernel)
  have k : Seq [p] (imp (LimitPair.limit.change 30 1) (RankPair.directed.change 30 1)) :=
    (Seq.mp.liftTree (.generalize 30 LimitPair.derive)).inst 1 (by decide +kernel)
  have z := k.mp (Seq.pair d (Seq.pair l s))
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have w : Seq [p] (ex RankRule.H ((RankCover.input.change 30 1).change 31 3)) := by
    apply Seq.obtainEx g _ (fresh (by decide +kernel)) (by decide +kernel)
    have r : Seq [Nested.graph RankRule.H,p] (Nested.graph RankRule.H) := Seq.top
    exact Seq.witness RankRule.H (Seq.pair (Seq.pair r.first
      (Seq.pair r.second.first (Seq.pair r.second.second z.weak))) t.weak)
  exact w.intro.proof

def readyRank := (RankCover.input.change 30 27).change 31 D

def ranksAt : Rule layered (ex RankRule.H readyRank) := by
  have r : Seq [] (imp rankData (ex RankRule.H readyRank)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 rankInput))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  exact LTF.U1.cut fromLayered r.proof

def pairs : Rule RankCover.input (all 32 (all 33
    (imp RankPair.both (edge 31 32 33)))) := by
  let Γ := [RankPair.both,RankCover.input]
  have h : Seq Γ RankCover.input := Seq.top.weak
  have t := (Seq.mp.liftTree LevelQuery.derive).mp
    ((Seq.mp.liftTree RankPair.derive).mp h.first)
  have c : Seq Γ (iff (EntryCanon.query 31 32 33) (edge 31 32 33)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 31 (by decide +kernel)).inst 32 (by decide +kernel)).inst 33 (by decide +kernel)
  have w := c.first.mp (t.spec.spec.mp Seq.top)
  exact (Seq.gen 32 (Seq.gen 33 w.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

def queryPair : Rule layered (tests D (Height.cell D)) := by
  have u : Seq [layered] (ex RankRule.H readyRank) :=
    (Seq.mp.liftTree ranksAt).mp Seq.top
  have r : Seq [readyRank,layered] (imp readyRank
      (all 32 (all 33 (imp (conj (mem 32 D) (mem 33 D)) (edge D 32 33))))) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 pairs))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have v : Seq [readyRank,layered] (tests D (Height.cell D)) :=
    Alpha.convert (r.mp Seq.top) (by decide +kernel)
  exact (Seq.obtainEx u v (fresh (by decide +kernel)) (by decide +kernel)).intro.proof

def orderedSome : Rule layered
    (tests D (ex 123 (conj (mem 123 D) (Lift.ordered 123 15 16)))) := by
  have h : Seq [layered] (tests D (Height.cell D)) := ⟨queryPair⟩
  have e : Seq [layered] (tests D (ex 123 (conj (mem 123 D) (Lift.ordered 123 15 16)))) :=
    Alpha.convert h (by decide +kernel)
  exact e.intro.proof

def located : Rule (Height.cell D) (all 123 (imp (pairAt 123) (mem 123 D))) := by
  let Γ := [pairAt 123,Height.cell D]
  have h : Seq Γ (Height.cell D) := Seq.top.weak
  have k : Seq Γ (imp (pairAt 7) (imp (pairAt 123) (eq 7 123))) :=
    (Seq.mp.liftTree (.generalize 13 PairExt.unique)).inst 123 (by decide +kernel)
  have a : Seq Γ (mem 123 D) := by
    apply Seq.obtainEx h _ (fresh (by decide +kernel)) (by decide +kernel)
    have g : Seq (conj (mem 7 D) (pairAt 7)::Γ) (conj (mem 7 D) (pairAt 7)) := Seq.top
    exact eqMove ((k.weak.mp g.second).mp Seq.top.weak) g.first rfl
  exact (Seq.gen 123 a.intro (fresh (by decide +kernel))).intro.proof

def orderedMem : Rule layered
    (tests D (all 123 (imp (Lift.ordered 123 15 16) (mem 123 D)))) :=
  LTF.U1.cut queryPair (underAll 15 (underAll 16 (underImp (inSquare D) located)))

end LTF.UG2.Square
