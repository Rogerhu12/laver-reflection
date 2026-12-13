import LTF.UG2.LowSites

/-! G14. The old domain is itself a level below the new height.
Take its tables at arbitrary internal arities from the elementary
inclusion in the frame. -/
namespace LTF.UG2.HighProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered layer inclusion)
open Height (D V i)
open Relation (fresh)
open Small (level rank)

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def subset (x y : Nat) := all 15 (imp (mem 15 x) (mem 15 y))

private def stage : Rule (level 27 30)
    (all 128 (all 121 (imp (layer 128 121) (subset 121 D)))) := by
  let Γ := [layer 128 121,level 27 30]
  have t : Rule (level 27 30) Square.rankData := Alpha.sound 96 _ _ (by decide +kernel)
  have h : Seq Γ Square.rankData := (Seq.mp.liftTree t).mp Seq.top.weak
  have r : Seq Γ (imp Square.rankData (Endpoint.trans D)) :=
    ((Seq.mp.liftTree (.generalize 1 (.generalize 3 OpenB.transitiveDomain))).inst 27
      (by decide)).inst D (by decide)
  have m := (((Seq.mp.liftTree Square.innerLevels).mp h).spec.spec.mp Seq.top).first
  have s : Seq Γ (imp (mem 121 D) (all 41 (imp (mem 41 121) (mem 41 D)))) :=
    (r.mp h).inst 121 (by decide)
  have z : Seq Γ (subset 121 D) := Alpha.convert (s.mp m) (by decide)
  exact (Seq.gen 128 (Seq.gen 121 z.intro (fresh (by decide)))
    (fresh (by decide))).intro.proof

def above : Rule layered (imp (level 35 40) (imp (mem 27 i) (subset D V))) := by
  let Γ := [mem 27 i,level 35 40,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have q := (Seq.mp.liftTree LowProof.domainLevel).mp h
  have r : Seq Γ (imp (level 35 40) (all 128 (all 121
      (imp (conj (mem 128 i) (rank 128 121)) (subset 121 V))))) :=
    ((Seq.mp.liftTree (.generalize 27 (.generalize D stage))).inst i
      (by decide +kernel)).inst V (by decide +kernel)
  have s : Seq Γ (imp (conj (mem 27 i) (rank 27 30)) (subset D V)) :=
    ((r.mp Seq.top.weak).inst 27 (by decide +kernel)).inst D (by decide +kernel)
  exact (s.mp (Seq.pair Seq.top q.second)).intro.intro.intro.proof

def domainTruth : Rule inclusion (Small.truthOn 30) := by
  let Γ := [Small.arity,inclusion]
  have h : Seq Γ inclusion := Seq.top.weak
  have a := h.second.spec.mp (Seq.top : Seq Γ Small.arity)
  have z : Seq Γ (ex 101 (ex 102 (conj Small.syntaxAt (Small.tableAt 30)))) := by
    apply Seq.obtainEx a _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx Seq.top _ (fresh (by decide +kernel)) (by decide +kernel)
    exact Seq.witness 101 (Seq.witness 102 (Seq.pair Seq.top.first Seq.top.second.first))
  exact (Seq.gen 100 z.intro (fresh (by decide +kernel))).intro.proof

end LTF.UG2.HighProof
