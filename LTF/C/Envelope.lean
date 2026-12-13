import LTF.C.PairEnvelope
import LTF.C.RankPower
import LTF.C.RankCover
import LTF.C.LevelSubset

/-! Only the cutoff and a bound for the restricted range have to be
members of the level. The original graph can be arbitrary outside
the cutoff. Two applications of the hierarchy recursion bound the
Kuratowski pairs together. -/
namespace LTF.C.Hilbert.Envelope
open Formula RankRule Coordinate
open Truncated (definition)
open TruncatedMap (rangeOn output)
open RankPower (cover)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def bounds (v : Nat) := conj (mem 51 v) (mem 54 v)
def tests (v : Nat) := conj (bounds v) (conj (Coordinate.total 52 51) rangeOn)
def input := conj RankCover.input (tests 31)
def condition := conj (sub 51 60) (sub 54 60)
def first := conj (mem 60 31) condition
def second := conj (mem 61 31) (cover 60 61)
def third := conj (mem 62 31) (cover 61 62)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def into : Tree (imp RankCover.input (imp (bounds 31)
    (imp definition (imp rangeOn (mem 53 31))))) := by
  let Γ := [rangeOn,definition,bounds 31,RankCover.input]
  have d : Seq Γ definition := Seq.top.weak
  have r : Seq Γ rangeOn := Seq.top
  have h : Seq Γ RankCover.input := Seq.top.weak.weak.weak
  have u := (Seq.mp.liftTree RankCover.derive).mp h
  have a : Seq Γ (ex 60 first) := u.spec.spec.mp Seq.top.weak.weak
  have p := (Seq.mp.liftTree RankPower.derive).mp h.first
  have s := (Seq.mp.liftTree LevelSubset.derive).mp (Seq.pair h.first.first h.first.second.first)
  have t : Seq Γ (imp (mem 62 31) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 31)))) :=
    s.inst 62 (by decide)
  have k : Seq Γ (all 60 (imp (mem 60 31) (ex 62 (conj (mem 62 31) (cover 60 62))))) :=
    Alpha.convert p (by decide)
  have q : Seq Γ (imp (mem 61 31) (ex 62 third)) := k.inst 61 (by decide)
  have g : Seq Γ (mem 53 31) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    have x : Seq (first::Γ) first := Seq.top
    apply Seq.obtainEx (p.spec.weak.mp x.first) _ (fresh (by decide)) (by decide)
    have y : Seq (second::first::Γ) second := Seq.top
    apply Seq.obtainEx (q.weak.weak.mp y.first) _ (fresh (by decide)) (by decide)
    let Δ := third :: second :: first :: Γ
    have z : Seq Δ third := Seq.top
    have v : Seq Δ PairEnvelope.input :=
      Seq.pair x.second.weak.weak (Seq.pair y.second.weak z.second)
    have l := (((Seq.mp.liftTree PairEnvelope.derive).mp v).mp d.weak.weak.weak).mp r.weak.weak.weak
    have f : Seq Δ (imp PairEnvelope.result (mem 53 31)) :=
      (t.weak.weak.weak.mp z.first).inst 53 (by decide)
    exact f.mp l
  exact g.intro.intro.intro.intro.proof

def derive : Tree (imp input output) := by
  have h : Seq [input] input := Seq.top
  have d : Seq [input] output := by
    apply Seq.obtainEx (Seq.mp.liftTree Truncated.separate) _ (fresh (by decide)) (by decide)
    have u : Seq [definition,input] (imp definition (imp rangeOn (mem 53 31))) := ((Seq.mp.liftTree into).mp h.first.weak).mp h.second.first.weak
    have v := (u.mp Seq.top).mp h.second.second.second.weak
    have w := ((Seq.mp.liftTree TruncatedMap.fromDefinition).mp Seq.top).mp v
    exact Seq.witness 53 ((w.mp h.second.second.first.weak).mp h.second.second.second.weak)
  exact d.intro.proof

def allCuts (v : Nat) := all 51 (all 52 (all 54 (imp (tests v) (output.change 31 v))))

def universal : Tree (imp RankCover.input (allCuts 31)) := by
  unfold allCuts
  rw [change_same]
  have h : Seq [tests 31,RankCover.input] input := Seq.pair Seq.top.weak Seq.top
  have t := (Seq.mp.liftTree derive).mp h
  have a := Seq.gen 52 (Seq.gen 54 t.intro (fresh (by decide))) (fresh (by decide))
  exact (Seq.gen 51 a (fresh (by decide))).intro.proof

def closedProof : Tree (closed (imp input output)) := Tree.bindAll derive
end LTF.C.Hilbert.Envelope
