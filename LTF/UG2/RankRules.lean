import LTF.UG2.RankBounds

/-! Relativizing the recursion. A positive right-hand side bounds the
tested set by a subset of an earlier level. This supplies the missing
guard for the reverse implication in the stage equation. -/
namespace LTF.UG2.Absolute.RankTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.UG2.Relation (fresh)
open EntryCanon (query)
open Relativize (rel bounded ident together every)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def bilateral {Γ : List Formula} {p q : Formula} (i : Nat) (f : Fresh i Γ)
    (a : Seq (p::Γ) (here i)) (b : Seq (q::Γ) (here i))
    (u : Seq (here i::Γ) (reads p)) (v : Seq (here i::Γ) (reads q)) :
    Seq Γ (reads (all i (iff p q))) := by
  let y := iff (rel 250 p) (rel 250 q)
  have d : Seq Γ (iff (iff p q) (imp (here i) y)) := by
    apply Seq.pair
    · let Δ := here i::iff p q::Γ
      have r : Seq Δ (iff p q) := Seq.top.weak
      have g : Seq Δ (reads p) := u.intro.weak.weak.mp Seq.top
      have h : Seq Δ (reads q) := v.intro.weak.weak.mp Seq.top
      have s := Seq.intro (h.first.weak.mp (r.first.weak.mp (g.second.weak.mp Seq.top)))
      have t := Seq.intro (g.first.weak.mp (r.second.weak.mp (h.second.weak.mp Seq.top)))
      exact (Seq.pair s t).intro.intro
    · let Δ := imp (here i) y::Γ
      have r : Seq Δ (imp (here i) y) := Seq.top
      have x : Seq (p::Δ) (here i) := a.intro.weak.weak.mp Seq.top
      have z : Seq (q::Δ) (here i) := b.intro.weak.weak.mp Seq.top
      have m := (u.intro.weak.weak.mp x).first.mp Seq.top
      have n := (v.intro.weak.weak.mp z).first.mp Seq.top
      have s := (v.intro.weak.weak.mp x).second.mp ((r.weak.mp x).first.mp m)
      have t := (u.intro.weak.weak.mp z).second.mp ((r.weak.mp z).second.mp n)
      exact (Seq.pair s.intro t.intro).intro
  exact every i f d

def successor : Rule region (imp (bothHere 64 69) (reads (succAt 64 69))) := by
  let Γ := [bothHere 64 69,region]
  have t : Seq Γ region := Seq.top.weak
  have h : Seq Γ (bothHere 64 69) := Seq.top
  have a : Seq Γ (downAt 69 7) :=
    ((Seq.mp.liftTree down.proof).inst 69 (by decide)).inst 7 (by decide)
  have b : Seq Γ (downAt 64 7) :=
    ((Seq.mp.liftTree down.proof).inst 64 (by decide)).inst 7 (by decide)
  let q := imp (neg (mem 7 64)) (eq 7 64)
  have u : Seq (q::Γ) (here 7) := by
    let Δ := neg (here 7)::q::Γ
    have n : Seq Δ (neg (here 7)) := Seq.top
    have r : Seq Δ q := Seq.top.weak
    have m : Seq Δ (neg (mem 7 64)) :=
      Seq.deny (((b.mp t).mp h.first).weak.weak.weak.mp Seq.top) n.weak
    exact Seq.raa h.first.weak.weak (eqMove (r.mp m) n rfl)
  have d : Seq Γ (reads (succAt 64 69)) :=
    bilateral 7 (fresh (by decide)) (((a.mp t).mp h.second).weak.mp Seq.top) u
      (ident _) (ident _)
  exact d.intro.intro.proof

private def guard := [bothHere 71 72,here 70,region]

private def priorBounds : Seq (earlier 71 73 74 75::guard) (bothHere 74 75) := by
  let Γ := earlier 71 73 74 75::guard
  have h : Seq Γ (earlier 71 73 74 75) := Seq.top
  have b : Seq Γ (imp region (imp (here 70)
      (imp (query 70 74 75) (bothHere 74 75)))) :=
    (((Seq.mp.liftTree queryIn.proof).inst 70 (by decide)).inst 74 (by decide)).inst 75
      (by decide)
  exact ((b.mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak).mp h.second.first

private def rightBound : Seq (test 71 73::guard) (here 73) := by
  let Γ := earlier 71 73 74 75::ex 75 (earlier 71 73 74 75)::test 71 73::guard
  have h : Seq Γ (earlier 71 73 74 75) := Seq.top
  have r : Seq Γ region := Seq.top.weak.weak.weak.weak.weak
  have a : Seq Γ (bothHere 74 75) :=
    priorBounds.intro.weak.weak.weak.mp h
  have b : Seq Γ (imp (sub 73 75) (here 73)) :=
    (r.first.second.second.spec.mp a.second).inst 73 (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
  exact b.mp h.second.second

private def readPrior : Seq (here 73::guard) (reads (test 71 73)) := by
  let Γ := bothHere 74 75::here 73::guard
  have r : Seq Γ region := Seq.top.weak.weak.weak.weak
  have m : Seq Γ (bothHere 74 75) := Seq.top
  have a : Seq Γ (imp region (imp (here 70) (imp (bothHere 74 75)
      (reads (query 70 74 75))))) :=
    (((Seq.mp.liftTree queryRead.proof).inst 70 (by decide)).inst 74 (by decide)).inst 75
      (by decide)
  have b : Seq Γ (downAt 73 76) :=
    ((Seq.mp.liftTree down.proof).inst 73 (by decide)).inst 76 (by decide)
  have s : Seq Γ (reads (sub 73 75)) :=
    bounded 76 (fresh (by decide)) (((b.mp r).mp Seq.top.weak).weak.mp Seq.top)
      (ident _) (ident _)
  have d : Seq Γ (reads (earlier 71 73 74 75)) :=
    together (ident _) (together (((a.mp r).mp Seq.top.weak.weak.weak).mp m) s)
  exact twoEx 74 75 (fresh (by decide)) (fresh (by decide)) rfl
    (priorBounds.intro.weak.weak.mp Seq.top) d

private def atPair : Seq guard (reads (recursion 71 72)) := by
  have a : Seq guard (downAt 72 73) :=
    ((Seq.mp.liftTree down.proof).inst 72 (by decide)).inst 73 (by decide)
  have p : Seq guard (bothHere 71 72) := Seq.top
  have b := (a.mp Seq.top.weak.weak).mp p.second
  exact bilateral 73 (fresh (by decide)) (b.weak.mp Seq.top) rightBound (ident _) readPrior

def readLaws : Rule region (imp (here 70) (reads laws)) := by
  let Γ := [here 70,region]
  have t : Seq Γ region := Seq.top.weak
  have x : Seq Γ (imp region (imp (here 70)
      (imp (query 70 71 72) (bothHere 71 72)))) :=
    (((Seq.mp.liftTree queryIn.proof).inst 70 (by decide)).inst 71 (by decide)).inst 72
      (by decide)
  have y : Seq Γ (imp region (imp (here 70) (imp (bothHere 71 72)
      (reads (query 70 71 72))))) :=
    (((Seq.mp.liftTree queryRead.proof).inst 70 (by decide)).inst 71 (by decide)).inst 72
      (by decide)
  have k := ((x.mp t).mp Seq.top).weak.mp Seq.top
  have e := ((y.mp t).mp Seq.top).weak.mp Seq.top
  have d : Seq Γ (reads laws) := twoAll 71 72 (fresh (by decide)) (fresh (by decide))
    rfl k e (atPair.intro.weak.mp k)
  exact d.intro.intro.proof

end LTF.UG2.Absolute.RankTest

namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)

def successor : Rule region (imp (bothHere 4 5) (reads (succAt 4 5))) := by
  have a := Tree.generalize 64 (Tree.generalize 69 RankTest.successor)
  have b : Seq [] (imp region (imp (bothHere 4 5) (reads (succAt 4 5)))) :=
    ((Seq.mp.liftTree a).inst 4 (by decide)).inst 5 (by decide)
  exact b.proof

end LTF.UG2.Absolute
