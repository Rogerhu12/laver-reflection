/- Adapted for the G14 column construction from LTF/UG3/Square.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.U1.Geometry

namespace LTF.UG2.Column.Square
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

end LTF.UG2.Column.Square
