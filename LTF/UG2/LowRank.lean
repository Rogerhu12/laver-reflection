import LTF.UG2.LowTransfer
import LTF.UG2.AbsoluteRank
import LTF.UG2.Room

/-! G14. Identify the image of a lower limit stage by absolute
membership tests in the two ambient stages. -/
namespace LTF.UG2.LowProof
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Geometry (layered valid)
open Height (D)
open Small (level)
open Relativize (rel)
open Relation (fresh)
open Absolute (space)
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

private def lowerCheck : Rule (space D) (imp (mem 64 D) (imp (mem 68 D)
    (iff (level 64 68) (rel D (level 64 68))))) := by
  have a : Seq [] (imp (space D) (imp (mem 64 D) (imp (mem 68 D)
      (iff (level 64 68) (rel D (level 64 68)))))) :=
    (Seq.mp.liftTree (.generalize 250 Absolute.level)).inst D (by decide +kernel)
  exact a.proof

private def upperCheck : Rule (space 107) (imp (mem 70 107) (imp (mem 73 107)
    (iff (level 70 73) (rel 107 (level 70 73))))) := by
  have a : Seq [] (imp (space 107) (imp (mem 70 107) (imp (mem 73 107)
      (iff (level 70 73) (rel 107 (level 70 73)))))) :=
    (((Seq.mp.liftTree (.generalize 250 (.generalize 64 (.generalize 68
      Absolute.level)))).inst 107 (by decide +kernel)).inst 70 (by decide +kernel)).inst
      73 (by decide +kernel)
  exact a.proof

def ranks : Rule layered (imp (valid 108 106) rankImages) := by
  let Γ := [sourceCut,valid 108 106,layered]
  have h : Seq Γ layered := Seq.top.weak.weak
  have v : Seq Γ (valid 108 106) := Seq.top.weak
  have c : Seq Γ sourceCut := Seq.top
  have p := (((Seq.mp.liftTree scope).mp h).mp v).mp c
  have a := (Seq.mp.liftTree Absolute.domain).mp h
  have u : Seq Γ (imp (valid 108 106) (space 107)) :=
    (Seq.mp.liftTree (.generalize 73 Absolute.target)).inst 108 (by decide +kernel)
  have l := (((Seq.mp.liftTree lowerCheck).mp a).mp p.first.first).mp p.first.second
  have r := (((Seq.mp.liftTree upperCheck).mp (u.mp v)).mp p.second.second.first).mp
    p.second.second.second
  have t := ((Seq.mp.liftTree rankTransfer).mp v).mp p
  have z := r.second.mp (t.mp (l.first.mp c.second.first))
  have w := Seq.gen 70 (Seq.gen 73 z.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact (Seq.gen 64 (Seq.gen 68 w (fresh (by decide +kernel)))
    (fresh (by decide +kernel))).intro.intro.proof

end LTF.UG2.LowProof