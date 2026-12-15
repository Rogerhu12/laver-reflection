import LTF.UG3.Ascent
import LTF.UG3.CodedRank

/-! In the upward test the parent index is no longer needed once
the child index has been chosen. Its slot stores the child level. -/
namespace LTF.UG3.Ascent
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open Projection (within checkAt read32)
open Three (Proves)
set_option maxRecDepth 8192

private def allIn (r x : Nat) := all 31 (imp (mem 31 r) (imp (mem 31 33) (mem x 31)))
private def someAt (r x : Nat) := within r 31 (conj (mem 31 33) (mem x 31))
private def full (r : Nat) := all 31 (imp (mem 31 r) (imp (mem 31 33)
  (all 32 (imp (mem 32 r) (imp (mem 32 31) (allIn r 32))))))
private def checkNext (r x y : Nat) := within r 33 (conj (mem 33 31)
  (conj (allIn r x) (conj (someAt r y) (imp (allIn r y) (full r)))))
private def cap (r : Nat) := all 34 (imp (mem 34 r)
  (imp (all 31 (imp (mem 31 r) (imp (mem 31 34) (mem 31 32)))) (mem 34 33)))
private def stage (r : Nat) := all 33 (imp (mem 33 r) (imp (checkAt r 32 33)
  (all 34 (imp (mem 34 r) (imp (mem 34 32)
    (within r 32 (conj (checkNext r 34 32) (cap r))))))))
private def stages (r : Nat) := all 32 (imp (mem 32 r) (imp (mem 32 34) (stage r)))
private def previousRows (r g i : Nat) := all 64 (imp (mem 64 r) (imp (mem 64 i) (row r g 64)))

private theorem n31 : Three.Name 31 := by unfold Three.Name; decide
private theorem n32 : Three.Name 32 := by unfold Three.Name; decide
private theorem n33 : Three.Name 33 := by unfold Three.Name; decide
private theorem n34 : Three.Name 34 := by unfold Three.Name; decide

private def every32 : Proves (allIn 3 32) (allIn 4 32) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 33 n31 n33) (Three.atom 32 31 n32 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def some32 : Proves (someAt 3 32) (someAt 4 32) :=
  Three.choose 31 n31 (Three.andBoth (Three.atom 31 33 n31 n33) (Three.atom 32 31 n32 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def every34 : Proves (allIn 3 34) (allIn 4 34) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 33 n31 n33) (Three.atom 34 31 n34 n31)
    (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def uniformCode : Proves (full 3) (full 4) :=
  Three.bind 31 n31 (Three.combine (Three.atom 31 33 n31 n33) (Three.bind 32 n32
    (Three.combine (Three.atom 32 31 n32 n31) every32 (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)) (by repeat' first | decide | constructor)

private def read34 : Proves (checkNext 3 34 32) (checkNext 4 34 32) := by
  have a := Three.combine every32 uniformCode (by repeat' first | decide | constructor)
  have b := Three.andBoth some32 a (by repeat' first | decide | constructor)
  have c := Three.andBoth every34 b (by repeat' first | decide | constructor)
  have d := Three.andBoth (Three.atom 33 31 n33 n31) c (by repeat' first | decide | constructor)
  exact Three.choose 33 n33 d (by repeat' first | decide | constructor)

private def capCode : Proves (cap 3) (cap 4) := by
  have a := Three.combine (Three.atom 31 34 n31 n34) (Three.atom 31 32 n31 n32) (by repeat' first | decide | constructor)
  have b := Three.bind 31 n31 a (by repeat' first | decide | constructor)
  have c := Three.combine b (Three.atom 34 33 n34 n33) (by repeat' first | decide | constructor)
  exact Three.bind 34 n34 c (by repeat' first | decide | constructor)

private def stageCode : Proves (stage 3) (stage 4) := by
  have a := Three.andBoth read34 capCode (by repeat' first | decide | constructor)
  have b := Three.choose 32 n32 a (by repeat' first | decide | constructor)
  have c := Three.combine (Three.atom 34 32 n34 n32) b (by repeat' first | decide | constructor)
  have d := Three.bind 34 n34 c (by repeat' first | decide | constructor)
  have e := Three.combine read32 d (by repeat' first | decide | constructor)
  exact Three.bind 33 n33 e (by repeat' first | decide | constructor)

private def stagesCode : Proves (stages 3) (stages 4) := by
  have a := Three.combine (Three.atom 32 34 n32 n34) stageCode (by repeat' first | decide | constructor)
  exact Three.bind 32 n32 a (by repeat' first | decide | constructor)

private def hyp := conj OpenB.elementary Three.pairs
private def rawRow : Rule hyp (imp (row 3 31 32) (row 4 41 42)) := by
  have h : Seq [hyp] hyp := Seq.top
  have a := ((Seq.mp.liftTree (Three.transfer stageCode (by repeat' first | decide | constructor))).mp h).first
  have v : Seq [hyp] (imp (row 3 31 32) (row 4 41 42)) :=
    (Seq.mp.liftTree (Alpha.sound 96 _ _ (by decide +kernel))).mp a
  exact v.intro.proof

private def rawEarlier : Rule hyp (imp (previousRows 3 31 34) (previousRows 4 41 44)) := by
  have h : Seq [hyp] hyp := Seq.top
  have a := ((Seq.mp.liftTree (Three.transfer stagesCode (by repeat' first | decide | constructor))).mp h).first
  have v : Seq [hyp] (imp (previousRows 3 31 34) (previousRows 4 41 44)) :=
    (Seq.mp.liftTree (Alpha.sound 96 _ _ (by decide +kernel))).mp a
  exact v.intro.proof

def guarded := conj OpenB.elementary (Relative.entries 5 31 32 33 41 42 43)
def applyRows : Rule guarded (imp (rises 3 31 32) (rises 4 41 42)) := by
  let Γ := [rises 3 31 32,guarded]
  have h : Seq Γ guarded := Seq.top.weak
  have r : Seq Γ (rises 3 31 32) := Seq.top
  let p := h.second
  have d := Seq.pair h.first (Seq.pair p.first (Seq.pair p.second.first
    (Seq.pair p.second.second p.second.first)))
  have f := ((Seq.mp.liftTree (Δ:=Γ) (.generalize 34 (.generalize 44 rawRow))).inst 32
    (by decide +kernel)).inst 42 (by decide +kernel)
  have a : Seq Γ (row 4 41 42) := (f.mp d).mp r.first
  have b := ((Seq.mp.liftTree (Δ:=Γ) (.generalize 34 (.generalize 44 rawEarlier))).inst 32
    (by decide +kernel)).inst 42 (by decide +kernel)
  have y : Seq Γ (previousRows 4 41 42) := (b.mp d).mp r.second
  exact (Seq.pair a y).intro.intro.proof

end LTF.UG3.Ascent
