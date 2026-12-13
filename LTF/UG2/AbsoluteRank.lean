import LTF.UG2.AbsoluteLimit
import LTF.UG2.RankRules

/-! Absolute reading of a limit stage. The witness bounds and the
quantified stage equations are discharged before returning to the
binder convention used by the certificates. -/
namespace LTF.UG2.Absolute
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open EntryCanon (query)
open Relativize (rel together)
open LTF.UG2.Relation (fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

namespace RankTest
private def atGraph : Seq (bothHere 69 70::ctx) (reads matrix) := by
  let Γ := bothHere 69 70::ctx
  have r : Seq Γ region := Seq.top.weak.weak.weak
  have w : Seq Γ (bothHere 69 70) := Seq.top
  have x : Seq Γ (here 64) := Seq.top.weak.weak
  have y : Seq Γ (here 68) := Seq.top.weak
  have a : Seq Γ (imp region (imp (bothHere 70 69) (reads (functionOn 70 69)))) :=
    ((Seq.mp.liftTree functionRead.proof).inst 70 (by decide)).inst 69 (by decide)
  have b : Seq Γ (imp region (imp (here 70) (imp (bothHere 64 68)
      (reads (query 70 64 68))))) :=
    (((Seq.mp.liftTree queryRead.proof).inst 70 (by decide)).inst 64 (by decide)).inst 68
      (by decide)
  have s := ((Seq.mp.liftTree RankTest.successor).mp r).mp (Seq.pair x w.first)
  have f := (a.mp r).mp (Seq.pair w.second w.first)
  have e := ((b.mp r).mp w.second).mp (Seq.pair x y)
  have d := ((Seq.mp.liftTree readLaws).mp r).mp w.second
  exact together s (together f (together e d))

def derive : Seq ctx (reads (ex 69 (ex 70 matrix))) :=
  twoEx 69 70 (fresh (by decide)) (fresh (by decide)) rfl inside atGraph

end RankTest

private def align : Rule (reads (ex 69 (ex 70 RankTest.matrix))) (reads (Small.rank 64 68)) :=
  Canonical.convert (reads (ex 69 (ex 70 RankTest.matrix))) (reads (Small.rank 64 68))
    (by decide +kernel) (by decide +kernel) (by rfl)

def rank : Rule (space 250) (imp (mem 64 250) (imp (mem 68 250)
    (iff (Small.rank 64 68) (rel 250 (Small.rank 64 68))))) :=
  ((Seq.mp.liftTree align).mp RankTest.derive).intro.intro.intro.proof

def level : Rule (space 250) (imp (mem 64 250) (imp (mem 68 250)
    (iff (Small.level 64 68) (rel 250 (Small.level 64 68))))) := by
  have t : Seq [here 64,region] (reads (OpenB.read (B.EmbeddingFormula.limit (64 : Fin 140)))) :=
    ⟨limit⟩
  have w : Seq [here 68,here 64,region] (reads (Small.rank 64 68)) := ⟨rank⟩
  exact (together t.weak w).intro.intro.intro.proof

end LTF.UG2.Absolute
