import LTF.U1.Geometry

namespace LTF.UG3.Square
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
  exact ((Seq.mp.liftTree (Alpha.sound 64 src rankData (by decide))).mp x).intro.proof

private def rankInput : Rule (conj low domainStage)
    (ex RankRule.H ((RankCover.input.change 30 1).change 31 3)) := by
  let p := conj low domainStage
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide)
  have d : Seq [p] (LimitPair.down.change 30 1) :=
    Alpha.convert h.first.first.second.first (by decide)
  have l : Seq [p] (LimitPair.linear.change 30 1) :=
    Alpha.convert h.first.first.second.second (by decide)
  have s : Seq [p] (LimitPair.step.change 30 1) :=
    Alpha.convert h.first.second.second (by decide)
  have k : Seq [p] (imp (LimitPair.limit.change 30 1) (RankPair.directed.change 30 1)) :=
    (Seq.mp.liftTree (.generalize 30 LimitPair.derive)).inst 1 (by decide)
  have z := k.mp (Seq.pair d (Seq.pair l s))
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have w : Seq [p] (ex RankRule.H ((RankCover.input.change 30 1).change 31 3)) := by
    apply Seq.obtainEx g _ (fresh (by decide)) (by decide)
    have r : Seq [Nested.graph RankRule.H,p] (Nested.graph RankRule.H) := Seq.top
    exact Seq.witness RankRule.H (Seq.pair (Seq.pair r.first
      (Seq.pair r.second.first (Seq.pair r.second.second z.weak))) t.weak)
  exact w.intro.proof

def readyRank := (RankCover.input.change 30 27).change 31 D

def rankWitness : Rule rankData (ex RankRule.H readyRank) := by
  have r : Seq [] (imp rankData (ex RankRule.H readyRank)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 rankInput))).inst 27
      (by decide)).inst D (by decide)
  exact r.proof

def ranksAt : Rule layered (ex RankRule.H readyRank) :=
  LTF.U1.cut fromLayered rankWitness

private def pairs : Rule RankCover.input (all 32 (all 33
    (imp RankPair.both (edge 31 32 33)))) := by
  let Γ := [RankPair.both,RankCover.input]
  have h : Seq Γ RankCover.input := Seq.top.weak
  have t := (Seq.mp.liftTree LevelQuery.derive).mp
    ((Seq.mp.liftTree RankPair.derive).mp h.first)
  have c : Seq Γ (iff (EntryCanon.query 31 32 33) (edge 31 32 33)) :=
    (((Seq.mp.liftTree (.generalize 20 (.generalize 21 (.generalize 22
      EntryCanon.canonical)))).inst 31 (by decide)).inst 32 (by decide)).inst 33 (by decide)
  have w := c.first.mp (t.spec.spec.mp Seq.top)
  exact (Seq.gen 32 (Seq.gen 33 w.intro (fresh (by decide))) (fresh (by decide))).intro.proof

def queries : Rule rankData (tests D (Height.cell D)) := by
  have u : Seq [rankData] (ex RankRule.H readyRank) :=
    (Seq.mp.liftTree rankWitness).mp Seq.top
  have r : Seq [readyRank,rankData] (imp readyRank
      (all 32 (all 33 (imp (conj (mem 32 D) (mem 33 D)) (edge D 32 33))))) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 pairs))).inst 27
      (by decide)).inst D (by decide)
  have v : Seq [readyRank,rankData] (tests D (Height.cell D)) :=
    Alpha.convert (r.mp Seq.top) (by decide)
  exact (Seq.obtainEx u v (fresh (by decide)) (by decide)).intro.proof

def queryPair : Rule layered (tests D (Height.cell D)) :=
  LTF.U1.cut fromLayered queries

def orderedSome : Rule layered
    (tests D (ex 123 (conj (mem 123 D) (Lift.ordered 123 15 16)))) := by
  have h : Seq [layered] (tests D (Height.cell D)) := ⟨queryPair⟩
  have e : Seq [layered] (tests D (ex 123 (conj (mem 123 D) (Lift.ordered 123 15 16)))) :=
    Alpha.convert h (by decide)
  exact e.intro.proof

private def located : Rule (Height.cell D) (all 123 (imp (pairAt 123) (mem 123 D))) := by
  let Γ := [pairAt 123,Height.cell D]
  have h : Seq Γ (Height.cell D) := Seq.top.weak
  have k : Seq Γ (imp (pairAt 7) (imp (pairAt 123) (eq 7 123))) :=
    (Seq.mp.liftTree (.generalize 13 PairExt.unique)).inst 123 (by decide)
  have a : Seq Γ (mem 123 D) := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have g : Seq (conj (mem 7 D) (pairAt 7)::Γ) (conj (mem 7 D) (pairAt 7)) := Seq.top
    exact eqMove ((k.weak.mp g.second).mp Seq.top.weak) g.first rfl
  exact (Seq.gen 123 a.intro (fresh (by decide))).intro.proof

def orderedAt : Rule rankData
    (tests D (all 123 (imp (Lift.ordered 123 15 16) (mem 123 D)))) :=
  LTF.U1.cut queries (underAll 15 (underAll 16 (underImp (inSquare D) located)))

def orderedMem : Rule layered
    (tests D (all 123 (imp (Lift.ordered 123 15 16) (mem 123 D)))) :=
  LTF.U1.cut fromLayered orderedAt

end LTF.UG3.Square
