/- Adapted for the G14 column construction from LTF/UG3/Piece.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Layer

/-! The cut relation lies in the domain even when the uncut relation
has rank at or above the cut. Only the two coordinates are bounded. -/
namespace LTF.UG2.Column.Square
open LTF.C LTF.C.Hilbert LTF.U1 LTF.U1.Geometry
open LTF.C.Hilbert.Formula
open Height (pairAt D inSquare cell)
open PairEnvelope (cover)
set_option maxRecDepth 8192

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def twice : Rule (singleton 8 37 10) (Restriction.unordered 8 37 37 10) := by
  have s : Seq [singleton 8 37 10] (singleton 8 37 10) := Seq.top
  have a : Seq [singleton 8 37 10] (Restriction.unordered 8 37 37 10) := by
    apply Seq.gen 10 _ (fresh (by decide))
    apply Seq.pair
    · exact Seq.intro (Seq.intro (s.spec.first.weak.weak.mp Seq.top.weak))
    · apply Seq.intro
      apply s.spec.second.weak.mp
      have t : Seq [imp (neg (eq 10 37)) (eq 10 37),singleton 8 37 10]
          (imp (neg (eq 10 37)) (eq 10 37)) := Seq.top
      exact Seq.raa (t.weak.mp Seq.top) Seq.top
  exact a.intro.proof

def orderedToOp : Rule (Lift.ordered 34 37 38) (Ordered.op 34 37 38) := by
  let p := Lift.ordered 34 37 38
  let r := conj (Restriction.unordered 9 37 38 11) (Restriction.unordered 34 8 9 12)
  let a := conj (singleton 8 37 10) (ex 9 r)
  let b := ex 8 (ex 9 (conj (Restriction.unordered 8 37 37 10) r))
  have h : Seq [p] (ex 8 a) := Seq.top
  have d : Seq [p] b := by
    apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
    have w : Seq [a,p] a := Seq.top
    apply Seq.obtainEx w.second _ (fresh (by decide)) (by decide)
    exact Seq.witness 8 (Seq.witness 9 (Seq.pair
      ((Seq.mp.liftTree twice).mp w.first.weak) Seq.top))
  have t : Seq [p] (Ordered.op 34 37 38) := Alpha.convert d (by decide)
  exact t.intro.proof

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
  exact (((h.inst 15 (by decide)).inst 16 (by decide)).inst 121 (by decide)).proof

private def localPiece := piece 115 121 122
private def contained : Rule (ceilings 121) (imp localPiece
    (all 34 (imp (mem 34 122) (mem 34 62)))) := by
  let Γ := [mem 34 122,localPiece,ceilings 121]
  have h : Seq Γ localPiece := Seq.top.weak
  have a : Seq Γ (imp (mem 34 122) (Height.keep 34)) := h.first.inst 34 (by decide)
  have y : Seq Γ (mem 34 62) := by
    apply Seq.obtainEx (a.mp Seq.top) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let m := conj (inSquare D) (pairAt 34)
    let Δ := m::ex 16 m::Γ
    have g : Seq Δ m := Seq.top
    have u : Seq Δ (cell 122) := by
      let n := all 7 (neg (conj (mem 7 122) (pairAt 7)))
      have t : Seq (n::Δ) n := Seq.top
      exact Seq.deny (Seq.pair (Seq.top.weak.weak : Seq Δ (mem 34 122)) g.second).weak
        (t.inst 34 (by decide))
    have v := ((h.second.spec.spec.weak.weak.mp g.first).first.mp u).first
    have k : Seq Δ (ceilings 121) := Seq.top.weak.weak.weak.weak
    exact (((Seq.mp.liftTree smallMember).mp k).mp v).mp g.second
  exact (Seq.gen 34 y.intro (fresh (by decide))).intro.intro.proof

private def bound : Rule readyRank (imp (mem 121 D) (imp localPiece (mem 122 D))) := by
  let Γ := [localPiece,mem 121 D,readyRank]
  have r : Seq Γ readyRank := Seq.top.weak.weak
  have p : Seq Γ (imp ((RankPair.input.change 30 27).change 31 D)
      (RankPower.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 RankPower.derive))).inst 27
      (by decide)).inst D (by decide)
  have s : Seq Γ (imp ((LevelSubset.input.change 30 27).change 31 D)
      (LevelSubset.result.change 31 D)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 LevelSubset.derive))).inst 27
      (by decide)).inst D (by decide)
  have w := p.mp r.first
  have z := s.mp (Seq.pair r.first.first r.first.second.first)
  let a := conj (mem 61 D) (cover 121 61)
  let b := conj (mem 62 D) (cover 61 62)
  have i : Seq Γ (imp (mem 121 D) (ex 61 a)) := w.inst 121 (by decide)
  have w' : Seq Γ (all 60 (imp (mem 60 D) (ex 62 (conj (mem 62 D) (cover 60 62))))) :=
    Alpha.convert w (by decide)
  have j : Seq Γ (imp (mem 61 D) (ex 62 b)) := w'.inst 61 (by decide)
  have l : Seq Γ (imp (mem 62 D) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 D)))) := z.inst 62 (by decide)
  have result : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx (i.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx (j.weak.mp Seq.top.first) _ (fresh (by decide)) (by decide)
    let Δ := b::a::Γ
    have x : Seq Δ a := Seq.top.weak
    have y : Seq Δ b := Seq.top
    have q : Seq Δ (imp (all 34 (imp (mem 34 122) (mem 34 62))) (mem 122 D)) :=
      (l.weak.weak.mp y.first).inst 122 (by decide)
    exact q.mp (((Seq.mp.liftTree contained).mp (Seq.pair x.second y.second)).mp Seq.top.weak.weak)
  exact result.intro.intro.intro.proof

def pieceMem : Rule layered (all 115 (all 121 (all 122
    (imp (pieceAt 115 121 122) (mem 122 D))))) := by
  let Γ := [pieceAt 115 121 122,layered]
  have h : Seq Γ layered := Seq.top.weak
  have a := (Seq.mp.liftTree layerFacts).mp h
  have r := (Seq.mp.liftTree ranksAt).mp h
  have t : Seq Γ (mem 122 D) := by
    apply Seq.obtainEx (Seq.top : Seq Γ (pieceAt 115 121 122)) _ (fresh (by decide)) (by decide)
    let m := conj (layer 128 121) localPiece
    have w : Seq (m::Γ) m := Seq.top
    have v := (a.spec.spec.weak.mp w.first).first
    apply Seq.obtainEx r.weak _ (fresh (by decide)) (by decide)
    exact (((Seq.mp.liftTree bound).mp Seq.top).mp v.weak).mp w.second.weak
  have u := Seq.gen 121 (Seq.gen 122 t.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 115 u (fresh (by decide))).intro.proof

end LTF.UG2.Column.Square
