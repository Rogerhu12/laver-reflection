import LTF.UG2.Square
import LTF.UG2.Layers

/-! Adapted from integration/UG3, LTF/UG3/Piece.lean. The cut relation lies in the domain even when the uncut relation
has rank at or above the cut. Only the two coordinates are bounded. -/
namespace LTF.UG2.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (pairAt D inSquare cell)
open PairEnvelope (cover)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def orderedToOp : Rule (Lift.ordered 34 37 38) (Ordered.op 34 37 38) := by
  have h : Seq [] (all 13 (all 15 (all 16
      (imp (Lift.ordered 13 15 16) (Ordered.op 13 15 16))))) :=
    ⟨.generalize 13 (.generalize 15 (.generalize 16 Bounds.canonical))⟩
  exact (((h.inst 34 (by decide +kernel)).inst 37 (by decide +kernel)).inst 38 (by decide +kernel)).proof

private def ceilings (v : Nat) := conj (cover v 61) (cover 61 62)

private def estimate : Rule (ceilings 60) (imp (conj (mem 37 60) (mem 38 60))
    (imp (Lift.ordered 34 37 38) (mem 34 62))) := by
  let Γ := [Lift.ordered 34 37 38,conj (mem 37 60) (mem 38 60),ceilings 60]
  have h : Seq Γ (ceilings 60) := Seq.top.weak.weak
  exact ((((Seq.mp.liftTree PairEnvelope.boundPair).mp h).mp Seq.top.weak).mp
    ((Seq.mp.liftTree orderedToOp).mp Seq.top)).intro.intro.intro.proof

private def smallMember : Rule (ceilings 121)
    (imp (inSquare 121) (imp (pairAt 34) (mem 34 62))) := by
  have h : Seq [] (all 37 (all 38 (all 60 (imp (ceilings 60)
      (imp (conj (mem 37 60) (mem 38 60)) (imp (Lift.ordered 34 37 38) (mem 34 62))))))) :=
    ⟨.generalize 37 (.generalize 38 (.generalize 60 estimate))⟩
  exact (((h.inst 15 (by decide +kernel)).inst 16 (by decide +kernel)).inst 121 (by decide +kernel)).proof

private def localPiece := piece 41 121 122
private def contained : Rule (ceilings 121) (imp localPiece
    (all 34 (imp (mem 34 122) (mem 34 62)))) := by
  let Γ := [mem 34 122,localPiece,ceilings 121]
  have h : Seq Γ localPiece := Seq.top.weak
  have a : Seq Γ (imp (mem 34 122) (Height.keep 34)) := h.first.inst 34 (by decide +kernel)
  have y : Seq Γ (mem 34 62) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    let m := conj (inSquare D) (pairAt 34)
    let Δ := m::ex 16 m::Γ
    have g : Seq Δ m := Seq.top
    have u : Seq Δ (cell 122) := by
      let n := all 7 (neg (conj (mem 7 122) (pairAt 7)))
      have t : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair (Seq.top.weak.weak : Seq Δ (mem 34 122)) g.second).weak
        (t.inst 34 (by decide +kernel))
    have v := ((h.second.spec.spec.weak.weak.mp g.first).first.mp u).first
    have k : Seq Δ (ceilings 121) := Seq.top.weak.weak.weak.weak
    exact (((Seq.mp.liftTree smallMember).mp k).mp v).mp g.second
  exact (Seq.gen 34 y.intro (fresh (by decide +kernel))).intro.intro.proof

private def bound : Rule readyRank (imp (mem 121 D) (imp localPiece (mem 122 D))) := by
  let Γ := [localPiece,mem 121 D,readyRank]
  have r : Seq Γ readyRank := Seq.top.weak.weak
  have p : Seq Γ (imp ((RankPair.input.change 30 27).change 31 D)
      (RankPower.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPower.derive))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have s : Seq Γ (imp ((LevelSubset.input.change 30 27).change 31 D)
      (LevelSubset.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 LevelSubset.derive))).inst 27
      (by decide +kernel)).inst D (by decide +kernel)
  have w := p.mp r.first
  have z := s.mp (Seq.pair r.first.first r.first.second.first)
  let a := conj (mem 61 D) (cover 121 61)
  let b := conj (mem 62 D) (cover 61 62)
  have i : Seq Γ (imp (mem 121 D) (ex 61 a)) := w.inst 121 (by decide +kernel)
  have w' : Seq Γ (all 60 (imp (mem 60 D) (ex 62 (conj (mem 62 D) (cover 60 62))))) :=
    Alpha.convert w (by decide +kernel)
  have j : Seq Γ (imp (mem 61 D) (ex 62 b)) := w'.inst 61 (by decide +kernel)
  have l : Seq Γ (imp (mem 62 D) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 D)))) := z.inst 62 (by decide +kernel)
  have result : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx (i.mp Seq.top.weak) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (j.weak.mp Seq.top.first) _ (fresh (by decide +kernel)) (by decide +kernel)
    let Δ := b::a::Γ
    have x : Seq Δ a := Seq.top.weak
    have y : Seq Δ b := Seq.top
    have q : Seq Δ (imp (all 34 (imp (mem 34 122) (mem 34 62))) (mem 122 D)) :=
      (l.weak.weak.mp y.first).inst 122 (by decide +kernel)
    exact q.mp (((Seq.mp.liftTree contained).mp (Seq.pair x.second y.second)).mp Seq.top.weak.weak)
  exact result.intro.intro.intro.proof

def pieceMem : Rule layered (all 121 (all 122
    (imp (conj (mem 121 D) (piece 41 121 122)) (mem 122 D)))) := by
  let t := conj (mem 121 D) localPiece
  let Γ := [t,layered]
  have h : Seq Γ layered := Seq.top.weak
  have w : Seq Γ t := Seq.top
  have r := (Seq.mp.liftTree ranksAt).mp h
  have d : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx r _ (fresh (by decide +kernel)) (by decide +kernel)
    exact (((Seq.mp.liftTree bound).mp Seq.top).mp w.first.weak).mp w.second.weak
  exact (Seq.gen 121 (Seq.gen 122 d.intro (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.proof

end LTF.UG2.Square
