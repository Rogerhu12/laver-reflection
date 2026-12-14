import LTF.UG2.RelativeGrowth
import LTF.UG2.Representatives

/-! Four fixed formulas evaluated in the two structures. The closure
arguments discharge all relativizations, including the unrestricted
subset quantifier in the assertion about powers. -/
namespace LTF.UG2.InternalTests
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Geometry
open Height (D)
open Relation (fresh)
open Descent (edge)
open Relativize (rel)
open RelativeCell (reads)

set_option maxRecDepth 8192

def typed := all 62 (all 66 (imp (edge 73 62 66) (conj (mem 62 D) (mem 66 107))))
def frame := conj (Stable.closed D) (conj (Stable.closed 107) typed)

def agreement := all 81 (all 82 (all 83 (all 84 (all 85 (all 86 (imp (conj (edge 73 81 84) (conj (edge 73 82 85) (edge 73 83 86))) (imp (rel D (TransferCell.same 81 82 83)) (rel 107 (TransferCell.same 84 85 86)))))))))
private def reduceagreement : Rule (conj frame agreement) Agreement.transport := by
  let s := conj frame agreement
  let Γ := [TransferCell.same 81 82 83,
    conj (edge 73 81 84) (conj (edge 73 82 85) (edge 73 83 86)),s]
  have h : Seq Γ s := Seq.top.weak.weak
  have z : Seq Γ (conj (edge 73 81 84) (conj (edge 73 82 85) (edge 73 83 86))) := Seq.top.weak
  have e0 : Seq Γ (imp (edge 73 81 84) (conj (mem 81 D) (mem 84 107))) :=
    ((h.first.second.second.inst 81 (by decide +kernel)).inst 84 (by decide +kernel))
  have d0 := e0.mp z.first
  have e1 : Seq Γ (imp (edge 73 82 85) (conj (mem 82 D) (mem 85 107))) :=
    ((h.first.second.second.inst 82 (by decide +kernel)).inst 85 (by decide +kernel))
  have d1 := e1.mp z.second.first
  have e2 : Seq Γ (imp (edge 73 83 86) (conj (mem 83 D) (mem 86 107))) :=
    ((h.first.second.second.inst 83 (by decide +kernel)).inst 86 (by decide +kernel))
  have d2 := e2.mp z.second.second
  have m := Seq.mp.liftTree (Δ := []) (.generalize 101 (.generalize 81 (.generalize 82 (.generalize 83 RelativeTests.same))))
  have a : Seq Γ (imp (conj (Stable.closed D) (conj (mem 81 D) (conj (mem 82 D) (mem 83 D))))
      (reads D (TransferCell.same 81 82 83))) :=
    Seq.mp.liftTree ((m.inst D (by decide +kernel)).spec.spec.spec).proof
  have av := a.mp (Seq.pair (h.first.first) (Seq.pair (d0.first) (Seq.pair (d1.first) (d2.first))))
  have b : Seq Γ (imp (conj (Stable.closed 107) (conj (mem 84 107) (conj (mem 85 107) (mem 86 107))))
      (reads 107 (TransferCell.same 84 85 86))) :=
    Seq.mp.liftTree (((((m.inst 107 (by decide +kernel)).inst 84 (by decide +kernel)).inst 85 (by decide +kernel)).inst 86 (by decide +kernel))).proof
  have bv := b.mp (Seq.pair (h.first.second.first) (Seq.pair (d0.second) (Seq.pair (d1.second) (d2.second))))
  have k := bv.second.mp ((h.second.spec.spec.spec.spec.spec.spec.mp z).mp (av.first.mp Seq.top))
  have x5 := Seq.gen 85 (Seq.gen 86 k.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x3 := Seq.gen 83 (Seq.gen 84 x5 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x1 := Seq.gen 81 (Seq.gen 82 x3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact x1.intro.proof

def read := all 60 (all 64 (all 65 (all 62 (all 69 (all 67 (all 68 (all 66 (imp (conj (edge 73 60 69) (conj (edge 73 64 67) (conj (edge 73 65 68) (edge 73 62 66)))) (imp (rel D (TransferCell.reads 60 64 65 62)) (rel 107 (TransferCell.reads 69 67 68 66)))))))))))
private def reduceread : Rule (conj frame read) CommonSquare.transfersTests := by
  let s := conj frame read
  let Γ := [TransferCell.reads 60 64 65 62,
    conj (edge 73 60 69) (conj (edge 73 64 67) (conj (edge 73 65 68) (edge 73 62 66))),s]
  have h : Seq Γ s := Seq.top.weak.weak
  have z : Seq Γ (conj (edge 73 60 69) (conj (edge 73 64 67) (conj (edge 73 65 68) (edge 73 62 66)))) := Seq.top.weak
  have e0 : Seq Γ (imp (edge 73 60 69) (conj (mem 60 D) (mem 69 107))) :=
    ((h.first.second.second.inst 60 (by decide +kernel)).inst 69 (by decide +kernel))
  have d0 := e0.mp z.first
  have e1 : Seq Γ (imp (edge 73 64 67) (conj (mem 64 D) (mem 67 107))) :=
    ((h.first.second.second.inst 64 (by decide +kernel)).inst 67 (by decide +kernel))
  have d1 := e1.mp z.second.first
  have e2 : Seq Γ (imp (edge 73 65 68) (conj (mem 65 D) (mem 68 107))) :=
    ((h.first.second.second.inst 65 (by decide +kernel)).inst 68 (by decide +kernel))
  have d2 := e2.mp z.second.second.first
  have e3 : Seq Γ (imp (edge 73 62 66) (conj (mem 62 D) (mem 66 107))) :=
    h.first.second.second.spec.spec
  have d3 := e3.mp z.second.second.second
  have m := Seq.mp.liftTree (Δ := []) (.generalize 101 (.generalize 81 (.generalize 82 (.generalize 83 (.generalize 85 RelativeTests.read)))))
  have a : Seq Γ (imp (conj (conj (Stable.closed D) (conj (mem 60 D) (conj (mem 64 D) (mem 65 D)))) (mem 62 D))
      (reads D (TransferCell.reads 60 64 65 62))) :=
    Seq.mp.liftTree ((((((m.inst D (by decide +kernel)).inst 60 (by decide +kernel)).inst 64 (by decide +kernel)).inst 65 (by decide +kernel)).inst 62 (by decide +kernel))).proof
  have av := a.mp (Seq.pair (Seq.pair (h.first.first) (Seq.pair (d0.first) (Seq.pair (d1.first) (d2.first)))) (d3.first))
  have b : Seq Γ (imp (conj (conj (Stable.closed 107) (conj (mem 69 107) (conj (mem 67 107) (mem 68 107)))) (mem 66 107))
      (reads 107 (TransferCell.reads 69 67 68 66))) :=
    Seq.mp.liftTree ((((((m.inst 107 (by decide +kernel)).inst 69 (by decide +kernel)).inst 67 (by decide +kernel)).inst 68 (by decide +kernel)).inst 66 (by decide +kernel))).proof
  have bv := b.mp (Seq.pair (Seq.pair (h.first.second.first) (Seq.pair (d0.second) (Seq.pair (d1.second) (d2.second)))) (d3.second))
  have k := bv.second.mp ((h.second.spec.spec.spec.spec.spec.spec.spec.spec.mp z).mp (av.first.mp Seq.top))
  have x7 := Seq.gen 68 (Seq.gen 66 k.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x5 := Seq.gen 69 (Seq.gen 67 x7 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x3 := Seq.gen 65 (Seq.gen 62 x5 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x1 := Seq.gen 60 (Seq.gen 64 x3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact x1.intro.proof

def preserve := all 61 (all 65 (all 70 (all 68 (imp (conj (edge 73 61 70) (edge 73 65 68)) (imp (rel D (TransferCell.preserves 61 65)) (rel 107 (TransferCell.preserves 70 68)))))))
private def reducepreserve : Rule (conj frame preserve) CommonSquare.transfersAgreement := by
  let s := conj frame preserve
  let Γ := [TransferCell.preserves 61 65,
    conj (edge 73 61 70) (edge 73 65 68),s]
  have h : Seq Γ s := Seq.top.weak.weak
  have z : Seq Γ (conj (edge 73 61 70) (edge 73 65 68)) := Seq.top.weak
  have e0 : Seq Γ (imp (edge 73 61 70) (conj (mem 61 D) (mem 70 107))) :=
    ((h.first.second.second.inst 61 (by decide +kernel)).inst 70 (by decide +kernel))
  have d0 := e0.mp z.first
  have e1 : Seq Γ (imp (edge 73 65 68) (conj (mem 65 D) (mem 68 107))) :=
    ((h.first.second.second.inst 65 (by decide +kernel)).inst 68 (by decide +kernel))
  have d1 := e1.mp z.second
  have m := Seq.mp.liftTree (Δ := []) (.generalize 101 (.generalize 86 (.generalize 85 RelativeGrowth.preserves)))
  have a : Seq Γ (imp (conj (Stable.closed D) (conj (mem 61 D) (mem 65 D)))
      (reads D (TransferCell.preserves 61 65))) :=
    Seq.mp.liftTree ((((m.inst D (by decide +kernel)).inst 61 (by decide +kernel)).inst 65 (by decide +kernel))).proof
  have av := a.mp (Seq.pair (h.first.first) (Seq.pair (d0.first) (d1.first)))
  have b : Seq Γ (imp (conj (Stable.closed 107) (conj (mem 70 107) (mem 68 107)))
      (reads 107 (TransferCell.preserves 70 68))) :=
    Seq.mp.liftTree ((((m.inst 107 (by decide +kernel)).inst 70 (by decide +kernel)).inst 68 (by decide +kernel))).proof
  have bv := b.mp (Seq.pair (h.first.second.first) (Seq.pair (d0.second) (d1.second)))
  have k := bv.second.mp ((h.second.spec.spec.spec.spec.mp z).mp (av.first.mp Seq.top))
  have x3 := Seq.gen 70 (Seq.gen 68 k.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x1 := Seq.gen 61 (Seq.gen 65 x3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact x1.intro.proof

def cover := all 75 (all 81 (all 78 (all 84 (imp (edge 73 75 78) (imp (edge 73 81 84) (imp (rel D (RankGrowth.cover 75 81)) (rel 107 (RankGrowth.cover 78 84))))))))
private def reducecover : Rule (conj frame cover) RankGrowth.transport := by
  let s := conj frame cover
  let Γ := [RankGrowth.cover 75 81,
    edge 73 81 84,edge 73 75 78,s]
  have h : Seq Γ s := Seq.top.weak.weak.weak
  have e0 : Seq Γ (imp (edge 73 75 78) (conj (mem 75 D) (mem 78 107))) :=
    ((h.first.second.second.inst 75 (by decide +kernel)).inst 78 (by decide +kernel))
  have d0 := e0.mp Seq.top.weak.weak
  have e1 : Seq Γ (imp (edge 73 81 84) (conj (mem 81 D) (mem 84 107))) :=
    ((h.first.second.second.inst 81 (by decide +kernel)).inst 84 (by decide +kernel))
  have d1 := e1.mp Seq.top.weak
  have m := Seq.mp.liftTree (Δ := []) (.generalize 101 (.generalize 75 (.generalize 81 RelativeGrowth.cover)))
  have a : Seq Γ (imp (conj (Stable.closed D) (conj (mem 75 D) (mem 81 D)))
      (reads D (RankGrowth.cover 75 81))) :=
    Seq.mp.liftTree ((m.inst D (by decide +kernel)).spec.spec).proof
  have av := a.mp (Seq.pair (h.first.first) (Seq.pair (d0.first) (d1.first)))
  have b : Seq Γ (imp (conj (Stable.closed 107) (conj (mem 78 107) (mem 84 107)))
      (reads 107 (RankGrowth.cover 78 84))) :=
    Seq.mp.liftTree ((((m.inst 107 (by decide +kernel)).inst 78 (by decide +kernel)).inst 84 (by decide +kernel))).proof
  have bv := b.mp (Seq.pair (h.first.second.first) (Seq.pair (d0.second) (d1.second)))
  have k := bv.second.mp (((h.second.spec.spec.spec.spec.mp Seq.top.weak.weak).mp Seq.top.weak).mp (av.first.mp Seq.top))
  have x3 := Seq.gen 78 (Seq.gen 84 k.intro.intro.intro (fresh (by decide +kernel))) (fresh (by decide +kernel))
  have x1 := Seq.gen 75 (Seq.gen 81 x3 (fresh (by decide +kernel))) (fresh (by decide +kernel))
  exact x1.intro.proof

def matrix := conj agreement (conj (conj read preserve) cover)
def reduce : Rule (conj frame matrix) Representatives.transfers := by
  have h : Seq [conj frame matrix] (conj frame matrix) := Seq.top
  have a := (Seq.mp.liftTree reduceagreement).mp (Seq.pair h.first h.second.first)
  have b := (Seq.mp.liftTree reduceread).mp (Seq.pair h.first h.second.second.first.first)
  have c := (Seq.mp.liftTree reducepreserve).mp (Seq.pair h.first h.second.second.first.second)
  have d := (Seq.mp.liftTree reducecover).mp (Seq.pair h.first h.second.second.second)
  exact (Seq.pair a (Seq.pair (Seq.pair b c) d)).intro.proof

abbrev Input := Rule (conj layered (valid 73 106)) matrix
def transfer (t : Input) : Representatives.Transfer := by
  let p := conj layered (valid 73 106)
  have h : Seq [p] p := Seq.top
  have a := (Seq.mp.liftTree Stable.domain).mp h.first
  have b := (Seq.mp.liftTree Stable.target).mp h.second
  have d := (Seq.mp.liftTree RegularMap.typed).mp h.second
  have e := (Seq.mp.liftTree t).mp h
  exact ((Seq.mp.liftTree reduce).mp (Seq.pair
    (Seq.pair a (Seq.pair b d)) e)).intro.proof

end LTF.UG2.InternalTests
