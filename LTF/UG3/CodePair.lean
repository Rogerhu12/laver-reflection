import LTF.UG3.CodeClosure
import LTF.UG3.TruthBound

/-! Ordered pairs stay in every limit level. Two successive power
bounds over the doubleton of the coordinates contain its Kuratowski
pair. The actual pair object is arbitrary. -/
namespace LTF.UG3.CodeClosure
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open RankRule (H)
open Ordered (op)
open PairEnvelope (cover)
set_option maxRecDepth 8192

def pairClosed (r : Nat) := all 60 (all 61 (all 62 (imp (conj (mem 60 r) (mem 61 r))
  (imp (op 62 60 61) (mem 62 r)))))

private def prepared := conj RankPair.input (Endpoint.trans 31)
private def coordinates := conj (mem 37 31) (mem 38 31)
private def start := conj (Restriction.unordered 60 37 38 16) (mem 60 31)
private def first := conj (mem 61 31) (cover 60 61)
private def second := conj (mem 62 31) (cover 61 62)

private def onePair : Rule prepared (imp coordinates (imp (op 34 37 38) (mem 34 31))) := by
  let Γ := [op 34 37 38,coordinates,prepared]
  have h : Seq Γ prepared := Seq.top.weak.weak
  have u : Seq Γ (all 37 (all 38 (imp coordinates (ex 60 start)))) :=
    Alpha.convert ((Seq.mp.liftTree RankPair.derive).mp h.first) (by decide)
  have a := (Seq.mp.liftTree RankPower.derive).mp h.first
  have b : Seq Γ (all 61 (imp (mem 61 31) (ex 62 second))) := Alpha.convert a (by decide)
  have c : Seq Γ (imp (mem 62 31) (all 41 (imp (mem 41 62) (mem 41 31)))) :=
    h.second.inst 62 (by decide)
  have v : Seq Γ (mem 34 31) := by
    apply Seq.obtainEx (u.spec.spec.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    have x : Seq (start::Γ) start := Seq.top
    apply Seq.obtainEx (a.spec.weak.mp x.second) _ (fresh (by decide)) (by decide)
    have y : Seq (first::start::Γ) first := Seq.top
    apply Seq.obtainEx (b.spec.weak.weak.mp y.first) _ (fresh (by decide)) (by decide)
    let Δ := second::first::start::Γ
    have z : Seq Δ second := Seq.top
    have l : Seq Δ (iff (mem 37 60) (imp (neg (eq 37 37)) (eq 37 38))) :=
      x.first.weak.weak.inst 37 (by decide)
    have r : Seq Δ (iff (mem 38 60) (imp (neg (eq 38 37)) (eq 38 38))) :=
      x.first.weak.weak.inst 38 (by decide)
    have m := l.second.mp (Seq.intro (Seq.boom (Seq.ax (.refl 37)) Seq.top))
    have n := r.second.mp (Seq.intro (Seq.ax (.refl 38)))
    have k := ((Seq.mp.liftTree PairEnvelope.boundPair).mp (Seq.pair y.second.weak z.second)).mp
      (Seq.pair m n)
    have d : Seq Δ (imp (mem 34 62) (mem 34 31)) :=
      (c.weak.weak.weak.mp z.first).inst 34 (by decide)
    exact d.mp (k.mp Seq.top.weak.weak.weak)
  exact v.intro.intro.intro.proof

private def pairs : Rule prepared (pairClosed 31) := by
  let p := imp coordinates (imp (op 34 37 38) (mem 34 31))
  have d : Seq [prepared] p := ⟨onePair⟩
  have y := Seq.gen 37 (Seq.gen 38 (Seq.gen 34 d (fresh (by decide)))
    (fresh (by decide))) (fresh (by decide))
  have z : Seq [prepared] (pairClosed 31) := Alpha.convert y (by decide)
  exact z.intro.proof

def closedAtLevel : Rule Square.rankData (pairClosed 30) := by
  have h : Seq [Square.rankData] Square.rankData := Seq.top
  have t : Seq [Square.rankData] (imp Square.rankData (Endpoint.trans 30)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst 30 (by decide)
  have b : Seq [Square.rankData] (imp ((prepared.change 30 27).change 31 30)
      (pairClosed 30)) :=
    ((Seq.mp.liftTree (.generalize 30 (.generalize 31 pairs))).inst 27
      (by decide)).inst 30 (by decide)
  have y : Seq [Square.rankData] (pairClosed 30) := by
    apply Seq.obtainEx ((Seq.mp.liftTree Square.rankWitness).mp h) _ (fresh (by decide)) (by decide)
    have a : Seq [Square.readyRank,Square.rankData] Square.readyRank := Seq.top
    exact b.weak.mp (Seq.pair a.first (t.mp h).weak)
  exact y.intro.proof

end LTF.UG3.CodeClosure
