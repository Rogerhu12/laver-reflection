import LTF.UG2.ExtMap

/-! Traces compare membership in the values, not just graph entries.
Both directions use the same value witness from the original read. -/
namespace LTF.UG2.Extension
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Geometry (agrees identity layered escapes)
open LTF.U1.Junk (clearSlots)
open Height (memberOfValue inSquare D describes cell)
open Descent (edge)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def contextAt := conj (agrees 63 66) (describes D 67 66)

def transfer : Rule contextAt (describes D 67 63) := by
  let Γ := [inSquare D,contextAt]
  have a : Seq Γ contextAt := Seq.top.weak
  have d : Seq Γ (imp (mem 15 D) (all 105 (iff (edge 63 15 105) (edge 66 15 105)))) :=
    a.first.inst 15 (by decide)
  have e : Seq Γ (iff (edge 63 15 18) (edge 66 15 18)) :=
    (d.mp Seq.top.first).inst 18 (by decide)
  have h := a.second.spec.spec.mp Seq.top
  have p : Seq Γ (iff (cell 67) (memberOfValue 63)) := by
    apply Seq.pair
    · apply Seq.intro
      apply Seq.obtainEx (h.first.weak.mp Seq.top) _ (clearSlots (by decide)) (by decide)
      exact Seq.witness 18 (Seq.pair (e.second.weak.weak.mp Seq.top.first) Seq.top.second)
    · apply Seq.intro
      apply h.second.weak.mp
      have w : Seq (memberOfValue 63::Γ) (memberOfValue 63) := Seq.top
      apply Seq.obtainEx w _ (clearSlots (by decide)) (by decide)
      exact Seq.witness 18 (Seq.pair (e.first.weak.weak.mp Seq.top.first) Seq.top.second)
  exact (Seq.gen 15 (Seq.gen 16 p.intro (clearSlots (by decide)))
    (clearSlots (by decide))).intro.proof

private def fixed := all 94 (imp (mem 94 30) (edge 92 94 94))
private def guard := imp (neg (mem 100 27)) (eq 100 27)
private def motion := conj (mem 101 100) (neg (edge 92 101 101))
private def facts := conj (Endpoint.trans 27)
  (conj (RankRule.sub 27 30) fixed)

private def noMotion : Rule facts (escapes 92) := by
  let Γ := [motion,ex 101 motion,guard,facts]
  have m : Seq Γ motion := Seq.top
  have g : Seq Γ guard := Seq.top.weak.weak
  have f : Seq Γ facts := Seq.top.weak.weak.weak
  have t : Seq Γ (imp (mem 100 27) (all 41 (imp (mem 41 100) (mem 41 27)))) :=
    f.first.inst 100 (by decide)
  have a : Seq Γ (mem 101 27) := by
    let Δ := neg (mem 101 27)::Γ
    have n : Seq Δ (neg (mem 100 27)) := by
      have z : Seq (mem 100 27::Δ) (imp (mem 101 100) (mem 101 27)) :=
        (t.weak.weak.mp Seq.top).inst 101 (by decide)
      exact Seq.deny (z.mp m.first.weak.weak) Seq.top.weak
    have v : Seq Δ (mem 101 27) := eqMove (g.weak.mp n) m.first.weak rfl
    exact Seq.raa v Seq.top
  have s : Seq Γ (imp (mem 101 27) (mem 101 30)) := f.second.first.inst 101 (by decide)
  have l : Seq Γ (imp (mem 101 30) (edge 92 101 101)) := f.second.second.inst 101 (by decide)
  have e : Seq [facts] (escapes 92) := by
    apply Seq.gen 100 _ (clearSlots (by decide))
    apply Seq.intro
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide)) (by decide)
    exact Seq.boom (l.mp (s.mp a)) m.second
  exact e.intro.proof

def idle : Rule (conj layered identity) (escapes 92) := by
  let p := conj layered identity
  have h : Seq [p] p := Seq.top
  have t : Seq [p] (Endpoint.trans 27) := Alpha.convert h.first.second.first.first.first.first
    (by decide)
  have a : Seq [p] (((conj OpenB.low OpenB.domainStage).change 1 27).change 3 30) :=
    align (Seq.pair h.first.second.first.first h.first.second.second.first) (by decide)
  have b : Seq [p] (imp (((conj OpenB.low OpenB.domainStage).change 1 27).change 3 30)
      (FixedCut.facts 27 30)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 FixedCut.domain))).inst 27
      (by decide)).inst 30 (by decide)
  have s : Seq [p] (RankRule.sub 27 30) := Alpha.convert (b.mp a).first (by decide)
  exact ((Seq.mp.liftTree noMotion).mp (Seq.pair t (Seq.pair s h.second.second))).intro.proof

end LTF.UG2.Extension
