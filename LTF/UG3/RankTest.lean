import LTF.UG3.LocalEquation

/-! Recover rankStage in both directions, with no requirement
that the ambient limit level contain omega. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (Same)
open EntryCanon (query)
set_option maxRecDepth 8192

private def successor : Rule (Endpoint.trans 200) (imp (mem 64 200)
    (imp (mem 51 200) (sameIn 200 (succAt 64 51)))) := by
  let Γ := [mem 51 200,mem 64 200,Endpoint.trans 200]
  have m : Seq Γ (mem 64 200) := Seq.top.weak
  have u : Space Γ 200 := room Seq.top.weak.weak
  have l : Seq Γ (imp (mem 7 51) (mem 7 200)) := u.down Seq.top
  have r := either (u.down m) (byEq m (i:=7) (by decide))
  have d : Same Γ 200 (succAt 64 51) := Relativize.universal (Relativize.same _)
    (boundIff l r (fresh (by decide))) (fresh (by decide))
  exact d.intro.intro.intro.proof

private def points := twoPoints 200 64 68
private def interior (u : RankInputs) : Rule (Relative.model 200) (imp points
    (imp (mem 51 200) (imp (mem 52 200) (sameIn 200 body)))) := by
  let Γ := [mem 52 200,mem 51 200,points,Relative.model 200]
  have m : Seq Γ (Relative.model 200) := Seq.top.weak.weak.weak
  have x : Seq Γ points := Seq.top.weak.weak
  have a := ((Seq.mp.liftTree (readLaws u)).mp m).mp Seq.top
  have b := (((Seq.mp.liftTree successor).mp m.first).mp x.first).mp Seq.top.weak
  have c := (((Seq.mp.liftTree (functionOn u)).mp a).mp Seq.top.weak).mp Seq.top
  have t : Seq Γ (coordinateTest 200 (query 52 64 68) 64 68) :=
    a.second.spec.inst 68 (by decide)
  have d := sameAt t x.first x.second
  have e := (Seq.mp.liftTree ruleTest).mp a
  have s : Same Γ 200 body := Relativize.both b
    (Relativize.both c.weak (Relativize.both d.weak.weak e.weak.weak.weak))
  exact s.intro.intro.intro.intro.proof

private def compressed (u : RankInputs) : Rule basis (imp points
    (imp (surround 54) (sameIn 200 stage))) := by
  let Γ := [surround 54,points,basis]
  have h : Seq Γ basis := Seq.top.weak.weak
  have t := ((Seq.mp.liftTree (interior u)).mp h.first).mp Seq.top.weak
  have y : Same (mem 52 200::mem 51 200::Γ) 200 body :=
    (t.weak.weak.mp Seq.top.weak).mp Seq.top
  have z := ((Seq.mp.liftTree (entered u)).mp h).mp Seq.top
  have a := exBoth z y (fresh (by decide)) (fresh (by decide))
  exact a.intro.intro.intro.proof

private def renameStage : Rule (sameIn 200 stage) (sameIn 200 (Narrow.rank 64 68)) :=
  Alpha.sound 136 _ _ (by decide +kernel)

def rankTest (u : RankInputs) : Rule outer (imp (mem 64 200) (imp (mem 68 200)
    (sameIn 200 (Narrow.rank 64 68)))) := by
  let Γ := [mem 68 200,mem 64 200,outer]
  have a : Seq Γ points := Seq.pair Seq.top.weak Seq.top
  have h := (((Seq.mp.liftTree setup).mp (Seq.top.weak.weak : Seq Γ outer)).mp a.first).mp a.second
  have k := ((Seq.mp.liftTree (compressed u)).mp h.first).mp a
  have t : Seq Γ (sameIn 200 stage) := by
    apply Seq.obtainEx h.second _ (fresh (by decide)) (by decide)
    exact k.weak.mp Seq.top
  exact ((Seq.mp.liftTree renameStage).mp t).intro.intro.intro.proof

end LTF.UG3.Inward.Ranks
