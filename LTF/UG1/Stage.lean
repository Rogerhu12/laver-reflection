import LTF.UG1.StageTransfer
import LTF.UG1.RelSupply

/-! G06. Apply the image theorem to the very two stages and the very
last edge in the seed, then use ambient truth at the extended arity. -/
namespace LTF.UG1.Stage
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open Limit (fresh)
set_option maxRecDepth 16384

open U1.Geometry (restricted elementarity)

private def canon := Tree.generalize 20 (Tree.generalize 21
  (Tree.generalize 22 EntryCanon.canonical))

def imageAtCut : Rel.StageImage := by
  let Γ := [restricted]
  have h : Seq Γ restricted := Seq.top
  have s := h.first.first
  have d := s.second.second.second.second
  have r : Seq Γ (all 36 (all 37 (imp (query 87 36 37) (mem 37 82)))) :=
    Alpha.convert s.second.second.second.first.first.second (by decide +kernel)
  have a : Seq Γ (iff (query 87 80 27) (Descent.edge 87 80 27)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide +kernel)).inst 80 (by decide +kernel)).inst 27 (by decide +kernel)
  have b : Seq Γ (iff (query 87 81 90) (Descent.edge 87 81 90)) :=
    (((Seq.mp.liftTree canon).inst 87 (by decide +kernel)).inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have c : Seq Γ (iff (query 86 27 90) (Descent.edge 86 27 90)) :=
    (((Seq.mp.liftTree canon).inst 86 (by decide +kernel)).inst 27 (by decide +kernel)).inst 90 (by decide +kernel)
  have x : Seq Γ (imp (query 87 80 27) (mem 27 82)) :=
    (r.inst 80 (by decide +kernel)).inst 27 (by decide +kernel)
  have y : Seq Γ (imp (query 87 81 90) (mem 90 82)) :=
    (r.inst 81 (by decide +kernel)).inst 90 (by decide +kernel)
  have z := c.second.mp d.second.second.second.second.second.second
  have l := (Seq.mp.liftTree endpoints).mp h
  have f : Seq Γ (imp (conj (mem 27 82) (conj (stage 27 30)
      (conj (mem 90 82) (conj (stage 90 91) (query 86 27 90))))) Rel.image) :=
    (((((Seq.mp.liftTree transfer).mp h).inst 27 (by decide +kernel)).inst 30
      (by decide +kernel)).inst 90 (by decide +kernel)).inst 91 (by decide +kernel)
  have u := x.mp (a.second.mp d.second.first)
  have v := y.mp (b.second.mp d.second.second.first)
  exact (f.mp (Seq.pair u (Seq.pair l.first (Seq.pair v (Seq.pair l.second z))))).intro.proof

end LTF.UG1.Stage

namespace LTF.UG1
open LTF.U1 LTF.U1.Geometry

def restrictMap : Rule restricted elementarity := Rel.fromStageImage Stage.imageAtCut

end LTF.UG1
