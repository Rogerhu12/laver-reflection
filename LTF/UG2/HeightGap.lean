import LTF.U1.Boundary
import LTF.U1.Adjunction

/-! A height is outside its own level. The rule works even for a
nonfunctional hierarchy satisfying the recursion at every graph entry.
The minimal counterexample argument uses no external well-order. -/
namespace LTF.UG2.HeightGap
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open RankRule (H sub)
open EntryCanon (query)
open LTF.U1.Junk (clearSlots)
open LTF.U1 (Rule)
set_option maxRecDepth 8192

private def bad (i : Nat) := ex 3 (conj (query H i 3) (mem i 3))
private def nextBad (i : Nat) := ex 2 (conj (mem 2 i) (bad 2))
private def lower := RankPair.earlier 1 1 2 13
private def here := conj (query H 1 3) (mem 1 3)
private def first := conj (conj (mem 1 30) (bad 1))
  (all 2 (imp (mem 2 1) (neg (bad 2))))
private def failure := ex 0 (conj (mem 0 30) (bad 0))

private def down : Rule RankBridge.raw (imp (bad 1) (nextBad 1)) := by
  let Γ := [here,bad 1,RankBridge.raw]
  have g : Seq Γ RankBridge.raw := Seq.top.weak.weak
  have a : Seq Γ here := Seq.top
  have u : Seq Γ (iff (mem 1 3) (RankPair.test 1 1)) :=
    (g.spec.spec.mp a.first).inst 1 (by decide +kernel)
  have v : Seq [bad 1,RankBridge.raw] (nextBad 1) := by
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (u.first.mp a.second) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (clearSlots (by decide +kernel)) (by decide +kernel)
    let Δ := lower::ex 13 lower::Γ
    have m : Seq Δ lower := Seq.top
    have t : Seq Δ (imp (mem 2 1) (mem 2 13)) := m.second.second.inst 2 (by decide +kernel)
    have k : Seq Δ (bad 2) :=
      Alpha.convert (Seq.witness 13 (Seq.pair m.second.first (t.mp m.first))) (by decide +kernel)
    exact Seq.witness 2 (Seq.pair m.first k)
  exact v.intro.intro.proof

private def prem := conj (transitive 30) RankBridge.raw

private def noFailure : Rule prem (neg failure) := by
  have h : Seq [prem] prem := Seq.top
  let p := bad 0
  have names : (bad 0).Names := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  let s := all p.domain (imp (transitive p.domain) (imp p.inhabited p.firstIn))
  have d : Tree s := Tree.omitBind s s.bound (transitiveMinimumProof p names)
  have k : Seq [prem] (imp (transitive 30) (imp failure (ex 1 first))) :=
    (Seq.mp.liftTree d).inst 30 (by decide +kernel)
  have r : Seq [first,prem] first := Seq.top
  have v := ((Seq.mp.liftTree down).mp h.second.weak).mp r.first.second
  have z : Seq [first,prem] (all 2 (neg (conj (mem 2 1) (bad 2)))) := by
    apply Seq.gen 2 _ (clearSlots (by decide +kernel))
    exact Seq.deny Seq.top.second (r.second.spec.weak.mp Seq.top.first)
  have q : Seq [prem] (all 1 (neg first)) := Seq.gen 1 (Seq.deny z v) (clearSlots (by decide +kernel))
  exact (Seq.deny q.weak ((k.mp h.first).weak.mp Seq.top)).intro.proof

private def exclude : Rule prem (neg (bad 30)) := by
  have h : Seq [prem] prem := Seq.top
  have d : Seq [prem] (imp RankBridge.raw (imp (bad 30) (nextBad 30))) :=
    (Seq.mp.liftTree (Tree.generalize 1 down)).inst 30 (by decide +kernel)
  have e : Seq [bad 30,prem] failure :=
    Alpha.convert ((d.mp h.second).weak.mp Seq.top) (by decide +kernel)
  exact (Seq.deny e ((Seq.mp.liftTree noFailure).mp h).weak).intro.proof

def below : Rule (conj (transitive 30) LevelSubset.input) (neg (mem 30 31)) := by
  let p := conj (transitive 30) LevelSubset.input
  have h : Seq [p] p := Seq.top
  have n := (Seq.mp.liftTree exclude).mp (Seq.pair h.first h.second.first)
  have b : Seq [mem 30 31,p] (bad 30) :=
    Alpha.convert (Seq.witness 31 (Seq.pair h.second.second.weak
      (Seq.top : Seq [mem 30 31,p] (mem 30 31)))) (by decide +kernel)
  exact (Seq.deny b n.weak).intro.proof

private def atEndpoint : Rule (conj (Endpoint.trans 30) LevelSubset.input) (neg (mem 30 31)) := by
  let p := conj (Endpoint.trans 30) LevelSubset.input
  have h : Seq [p] p := Seq.top
  have d : Seq [p] (transitive 30) := Alpha.convert h.first (by decide +kernel)
  exact ((Seq.mp.liftTree below).mp (Seq.pair d h.second)).intro.proof

def domain : Rule (conj OpenB.low OpenB.domainStage) (neg (mem 1 3)) := by
  let p := conj OpenB.low OpenB.domainStage
  have h : Seq [p] p := Seq.top
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have t : Seq [p] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide +kernel)
  have j : Seq [p] (imp (conj (Endpoint.trans 1) (conj RankBridge.raw (query H 1 3)))
      (neg (mem 1 3))) :=
    ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 atEndpoint))).inst 1
      (by decide +kernel)).inst 3 (by decide +kernel)
  have r : Seq [p] (neg (mem 1 3)) := by
    apply Seq.obtainEx g _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact j.weak.mp (Seq.pair t.weak (Seq.pair Seq.top.first Seq.top.second.first))
  exact r.intro.proof

end LTF.UG2.HeightGap
