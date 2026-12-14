import LTF.UG1.IncludeAbsolute
import LTF.UG1.IncludeMove

/-! Move the inclusion test through two simultaneous queries of the
original graph and remove the ambient relativizations. -/

namespace LTF.UG1.Include
open LTF.C LTF.C.Hilbert LTF.U1
open LTF.C.Hilbert.Formula
open EntryCanon (query)
open LTF.U1.Geometry (restricted)
open LTF.UG1.Limit (fresh)
open LTF.UG1.Absolute
open LTF.UG1.Fixed (Rel useAt)
set_option maxRecDepth 32768

private def data := conj (query 86 60 62) (conj (query 86 61 63) (raw 60 61))
private def proofContext := [data,restricted]
private def members := conj (conj (mem 60 84) (mem 61 84)) (conj (mem 62 85) (mem 63 85))

private def bounds : Seq proofContext members := by
  have h : Seq proofContext restricted := Seq.top.weak
  have v : Seq proofContext data := Seq.top
  have k := (Seq.mp.liftTree Limit.actual).mp h.first.first
  have m : Seq proofContext (AtomicClause.maps 86 84 85) :=
    Limit.fastRename k.first (by decide +kernel)
  have t := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 34
    (Tree.generalize 31 (Tree.generalize 32 Tuple.domain))))
  have s := (((Seq.mp.liftTree (Δ := proofContext) t).inst 86 (by decide +kernel)).inst
    84 (by decide +kernel)).inst 85 (by decide +kernel)
  have a : Seq proofContext (imp (AtomicClause.maps 86 84 85) (imp (query 86 60 62)
      (mem 60 84))) := (s.inst 60 (by decide +kernel)).inst 62 (by decide +kernel)
  have b : Seq proofContext (imp (AtomicClause.maps 86 84 85) (imp (query 86 61 63)
      (mem 61 84))) := (s.inst 61 (by decide +kernel)).inst 63 (by decide +kernel)
  have x : Seq proofContext (imp (query 86 60 62) (mem 62 85)) :=
    (m.second.inst 60 (by decide +kernel)).inst 62 (by decide +kernel)
  have y : Seq proofContext (imp (query 86 61 63) (mem 63 85)) :=
    (m.second.inst 61 (by decide +kernel)).inst 63 (by decide +kernel)
  exact Seq.pair (Seq.pair ((a.mp m).mp v.first) ((b.mp m).mp v.second.first))
    (Seq.pair (x.mp v.first) (y.mp v.second.first))

private def low : Tree (law 84 60 61) := by
  have h : Seq [] (all 30 (all 60 (all 61 (law 30 60 61)))) := ⟨absolute⟩
  exact (h.inst 84 (by decide +kernel)).spec.spec.proof

private def high : Tree (law 85 62 63) := by
  have h : Seq [] (all 30 (all 60 (all 61 (law 30 60 61)))) := ⟨absolute⟩
  exact (((h.inst 85 (by decide +kernel)).inst 62 (by decide +kernel)).inst
    63 (by decide +kernel)).proof

def propagate : Rule restricted rawStep := by
  have h : Seq proofContext restricted := Seq.top.weak
  have v : Seq proofContext data := Seq.top
  have k := (Seq.mp.liftTree Truth.levelsReady).mp h
  have a := (Seq.mp.liftTree low).mp (Seq.pair k.first bounds.first)
  have b := (Seq.mp.liftTree high).mp (Seq.pair k.second bounds.second)
  have w := ((Seq.mp.liftTree transport).mp h).mp (Seq.pair v.first v.second.first)
  have t := b.second.mp (w.first.mp (a.first.mp v.second.second))
  have y := Seq.gen 63 t.intro (fresh (by decide +kernel))
  have z := Seq.gen 62 y (fresh (by decide +kernel))
  exact (Seq.gen 60 (Seq.gen 61 z (fresh (by decide +kernel))) (fresh (by decide +kernel))).intro.proof

end LTF.UG1.Include
