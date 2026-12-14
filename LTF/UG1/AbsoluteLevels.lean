import LTF.UG1.AbsoluteContain
import LTF.UG1.AbsoluteRead
import LTF.UG1.StageSmall

/-! Closure properties of an actual limit rank level and membership
of the lower endpoint rank in the upper endpoint rank. -/
namespace LTF.UG1.Absolute.Truth
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Ordered (op)
open Junk (clearSlots)
set_option maxRecDepth 16384

open RankRule (H)
open OpenB (read)
open LTF.UG1.Rel (fastConvert)

def level (i v : Nat) := ((conj OpenB.low OpenB.domainStage).change 1 i).change 3 v
def profile (u : Nat) := conj (closure u) (conj (Envelope.allCuts u)
  (conj (LevelSubset.result.change 31 u) (LevelQuery.cells u)))

private def law (i v : Nat) := imp (Endpoint.trans i) (imp (LimitPair.limit.change 30 i)
  (imp (InternalCut.stage i v) (RankCover.result.change 31 v)))

private def coverLaw : Tree (law 30 31) := by
  simp only [law,change_same]
  let Γ := [InternalCut.stage 30 31,LimitPair.limit,Endpoint.trans 30]
  have s : Seq Γ (InternalCut.stage 30 31) := Seq.top
  have u : Seq Γ LimitPair.limit := Seq.top.weak
  have d := (Seq.mp.liftTree LimitPair.derive).mp u
  have p : Seq Γ RankPair.input :=
    Seq.pair s.first (Seq.pair s.second.first (Seq.pair s.second.second d))
  have r := (Seq.mp.liftTree RankCover.derive).mp (Seq.pair p Seq.top.weak.weak)
  exact r.intro.intro.intro.proof

private def start := conj OpenB.low OpenB.domainStage
private def cover : Rule start (RankCover.result.change 31 3) := by
  have h : Seq [start] start := Seq.top
  have f : Seq [start] (Endpoint.trans 1) := Alpha.convert h.first.first.first (by decide +kernel)
  have d : Seq [start] (LimitPair.down.change 30 1) :=
    Alpha.convert h.first.first.second.first (by decide +kernel)
  have s : Seq [start] (LimitPair.linear.change 30 1) :=
    Alpha.convert h.first.first.second.second (by decide +kernel)
  have t : Seq [start] (LimitPair.step.change 30 1) := Alpha.convert h.first.second.second (by decide +kernel)
  have l : Seq [start] (LimitPair.limit.change 30 1) := Seq.pair d (Seq.pair s t)
  have g := (Seq.mp.liftTree Nested.hierarchy).mp h.second
  have k : Seq [start] (law 1 3) :=
    ((Seq.mp.liftTree (Tree.generalize 30 (Tree.generalize 31 coverLaw))).inst 1
      (by decide +kernel)).inst 3 (by decide +kernel)
  have y : Seq [start] (RankCover.result.change 31 3) := by
    apply Seq.obtainEx g _ (clearSlots (by decide +kernel)) (by decide +kernel)
    exact ((k.mp f).mp l).weak.mp Seq.top
  exact y.intro.proof

private def properties : Rule start (profile 3) := by
  have h : Seq [start] start := Seq.top
  have c := (Seq.mp.liftTree cover).mp h
  have f := (Seq.mp.liftTree FixedCut.domain).mp h
  have u := (Seq.mp.liftTree InternalCut.domain).mp h
  have t := (Seq.mp.liftTree OpenB.transitiveDomain).mp h
  have p := (Seq.mp.liftTree OpenB.domainPairs).mp h
  exact (Seq.pair (Seq.pair t (Seq.pair c u.first))
    (Seq.pair u.second (Seq.pair f.second.first p))).intro.proof

def propertiesAt := Tree.generalize 1 (Tree.generalize 3 properties)

private def core : Rule OpenB.domainStage (LTF.UG1.Stage.stage 1 3) := by
  have g := (Seq.mp.liftTree Nested.hierarchy).mp (Seq.top : Seq [OpenB.domainStage] OpenB.domainStage)
  have z : Seq [OpenB.domainStage] (ex H (LTF.UG1.Stage.core 1 3 H)) := by
    apply Seq.obtainEx g _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have h : Seq [Nested.graph H,OpenB.domainStage] (Nested.graph H) := Seq.top
    exact Seq.witness H (Seq.pair h.second.first (Seq.pair h.second.second h.first))
  exact (fastConvert z (q := LTF.UG1.Stage.stage 1 3) (by decide +kernel)).intro.proof

def lowerRank : Rule (level 82 84) (imp (level 83 85) (imp (mem 82 83) (mem 84 85))) := by
  let Γ := [mem 82 83,level 83 85,level 82 84]
  have h : Seq Γ (level 82 84) := Seq.top.weak.weak
  have a : Seq Γ (transitive 82) := Alpha.convert h.first.first.first (by decide +kernel)
  have k : Seq Γ (imp ((OpenB.domainStage.change 1 82).change 3 84)
      (LTF.UG1.Stage.stage 82 84)) :=
    ((Seq.mp.liftTree (Tree.generalize 1 (Tree.generalize 3 core))).inst 82 (by decide +kernel)).inst
      84 (by decide +kernel)
  have t := k.mp h.second
  let w := conj (mem 52 85) (LTF.UG1.Stage.core 82 32 52)
  let p := conj (mem 32 85) (ex 52 w)
  let s := Tree.generalize 1 (Tree.generalize 3 (Tree.generalize 31 LTF.UG1.Stage.small))
  have f : Seq Γ (imp (conj (level 83 85) (mem 82 83)) (ex 32 p)) :=
    (((Seq.mp.liftTree s).inst 83 (by decide +kernel)).inst 85 (by decide +kernel)).inst 82 (by decide +kernel)
  let j := Tree.generalize 90 (Tree.generalize 91 (Tree.generalize 92 LTF.UG1.Stage.unique))
  have u : Seq Γ (imp (conj (transitive 82) (conj (LTF.UG1.Stage.stage 82 32)
      (LTF.UG1.Stage.stage 82 84))) (eq 32 84)) :=
    (((Seq.mp.liftTree j).inst 82 (by decide +kernel)).inst 32 (by decide +kernel)).inst 84 (by decide +kernel)
  have z : Seq Γ (mem 84 85) := by
    apply Seq.obtainEx (f.mp (Seq.pair Seq.top.weak Seq.top)) _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have d : Seq (p::Γ) p := Seq.top
    apply Seq.obtainEx d.second _ (clearSlots (by decide +kernel)) (by decide +kernel)
    have v : Seq (w::p::Γ) (LTF.UG1.Stage.stage 82 32) := Seq.witness 52 Seq.top.second
    have e := u.weak.weak.mp (Seq.pair a.weak.weak (Seq.pair v t.weak.weak))
    exact eqMove e d.first.weak rfl
  exact z.intro.intro.intro.proof

end LTF.UG1.Absolute.Truth
