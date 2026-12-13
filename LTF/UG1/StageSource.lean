import LTF.UG1.StageAbsolute
import LTF.UG1.StageSmall
import LTF.UG1.FixedHere

/-! Read the two supplied rank witnesses and also supply small hierarchies
at arbitrary indices below the domain height. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Limit (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open U1.Geometry (restricted)
open OpenB (read)
open Compare (localStage closedUnder)

private def top := OpenB.topCore 1 3

private def erase : Rule OpenB.domainStage (stage 1 3) := by
  let Γ := [top, ex 7 top, OpenB.domainStage]
  have d : Seq Γ top := Seq.top
  have e : Seq Γ (query 7 1 3) := Alpha.convert d.second.second.first (by decide)
  have r : Seq Γ (Endpoint.rule 7) := Limit.rename d.second.second.second (by decide +kernel)
  have u : Seq Γ (Coordinate.total 7 6) := Alpha.convert d.second.first.second (by decide)
  have a : Seq Γ (iff (mem 36 6) (imp (neg (mem 36 1)) (eq 36 1))) :=
    d.first.inst 36 (by decide)
  have x : Seq (mem 36 1::Γ) (mem 36 6) :=
    a.second.weak.mp (Seq.intro (Seq.boom Seq.top.weak Seq.top))
  have l : Seq (mem 36 1::Γ) (ex 37 (query 7 36 37)) := by
    apply Seq.obtainEx (u.spec.weak.mp x) _ (fresh (by decide)) (by decide)
    exact Seq.witness 37 Seq.top.first
  have z := Seq.gen 36 l.intro (fresh (by decide))
  have w : Seq [OpenB.domainStage] (ex 7 (core 1 3 7)) := by
    have t : Seq [OpenB.domainStage] (ex 6 (ex 7 top)) := Seq.top
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top (Seq.witness 7 (Seq.pair e (Seq.pair z r)))
      (fresh (by decide)) (by decide)
  have g : Seq [OpenB.domainStage] (stage 1 3) := Limit.rename w (by decide +kernel)
  exact g.intro.proof

def endpoints : Rule restricted (conj (stage 27 30) (stage 90 91)) := by
  have h : Seq [restricted] restricted := Seq.top
  have l := h.first.second.second
  have t := Tree.generalize 1 (Tree.generalize 3 erase)
  have a : Seq [restricted] (imp ((OpenB.domainStage.change 1 27).change 3 30) (stage 27 30)) :=
    ((Seq.mp.liftTree t).inst 27 (by decide)).inst 30 (by decide)
  have b : Seq [restricted] (imp ((OpenB.domainStage.change 1 90).change 3 91) (stage 90 91)) :=
    ((Seq.mp.liftTree t).inst 90 (by decide)).inst 91 (by decide)
  exact (Seq.pair (a.mp (Limit.rename l.first (by decide +kernel)))
    (b.mp (Limit.rename l.second.first (by decide +kernel)))).intro.proof

def level (a v : Nat) := ((conj OpenB.low OpenB.domainStage).change 1 a).change 3 v

def contextLevels : Rule restricted (conj (level 82 84) (level 83 85)) := by
  have h : Seq [restricted] restricted := Seq.top
  have r := h.first.first.second.first
  have l : Seq [restricted] (level 82 84) :=
    Limit.rename (Seq.pair r.first r.second.second.second.second.first) (by decide +kernel)
  have u : Seq [restricted] (level 83 85) :=
    Limit.rename (Seq.pair r.second.first r.second.second.second.second.second) (by decide +kernel)
  exact (Seq.pair l u).intro.proof

private def closing : Rule (conj OpenB.low OpenB.domainStage) (closedUnder 3) := by
  have h : Seq [conj OpenB.low OpenB.domainStage] (conj OpenB.low OpenB.domainStage) := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree OpenB.transitiveDomain).mp h)
    ((Seq.mp.liftTree FixedCut.domain).mp h).second.first).intro.proof

def bothClosed : Rule restricted (conj (closedUnder 84) (closedUnder 85)) := by
  have h : Seq [restricted] restricted := Seq.top
  have d := (Seq.mp.liftTree contextLevels).mp h
  have t := Tree.generalize 1 (Tree.generalize 3 closing)
  have a : Seq [restricted] (imp (level 82 84) (closedUnder 84)) :=
    ((Seq.mp.liftTree t).inst 82 (by decide)).inst 84 (by decide)
  have b : Seq [restricted] (imp (level 83 85) (closedUnder 85)) :=
    ((Seq.mp.liftTree t).inst 83 (by decide)).inst 85 (by decide)
  exact (Seq.pair (a.mp d.first) (b.mp d.second)).intro.proof

def source := ex 61 (conj (mem 61 84) (localStage 84 60 61))

def getSmall : Rule restricted (imp (mem 60 82) source) := by
  let Γ := [mem 60 82,restricted]
  have d := (Seq.mp.liftTree contextLevels).mp (Seq.top.weak : Seq Γ restricted)
  have t := Tree.generalize 1 (Tree.generalize 3 (Tree.generalize 31 small))
  have u : Seq Γ (imp (conj (level 82 84) (mem 60 82))
      (ex 32 (conj (mem 32 84) (localStage 84 60 32)))) :=
    (((Seq.mp.liftTree t).inst 82 (by decide)).inst 84 (by decide)).inst 60 (by decide)
  have g : Seq Γ source := Limit.rename (u.mp (Seq.pair d.first Seq.top)) (by decide +kernel)
  exact g.intro.intro.proof

def existsRank := all 60 (imp (mem 60 82) (ex 61 (conj (mem 61 84) (stage 60 61))))

private def dropBound : Rule (localStage 84 60 61) (stage 60 61) := by
  have d : Seq [localStage 84 60 61] (stage 60 61) := by
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    exact Seq.witness 52 Seq.top.second
  exact d.intro.proof

def supplyRanks : Rule restricted existsRank := by
  let Γ := [mem 60 82,restricted]
  have w : Seq Γ source := ((Seq.mp.liftTree getSmall).mp Seq.top.weak).mp Seq.top
  have d : Seq Γ (ex 61 (conj (mem 61 84) (stage 60 61))) := by
    apply Seq.obtainEx w _ (fresh (by decide +kernel)) (by decide)
    exact Seq.witness 61 (Seq.pair Seq.top.first ((Seq.mp.liftTree dropBound).mp Seq.top.second))
  exact (Seq.gen 60 d.intro (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Stage
