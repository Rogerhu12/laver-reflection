import LTF.UG4.Layers
import LTF.UG4.Visibility

namespace LTF.UG4.PairSize
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Prefix (fresh)
open PairEnvelope (cover)
set_option maxRecDepth 8192

def power : Rule Slice.closure (imp (mem 31 30) (ex 61 Slice.first)) := by
  have h : Seq [Slice.closure] Slice.closure := Seq.top
  have e : Seq [Slice.closure] (imp (mem 31 30)
      (ex 62 (conj (mem 62 30) (RankPower.isPower.change 60 31)))) :=
    h.first.inst 31 (by decide)
  let p := conj (mem 62 30) (RankPower.isPower.change 60 31)
  have y : Seq [p,mem 31 30,Slice.closure] p := Seq.top
  have m : Seq [p,mem 31 30,Slice.closure] (ex 62 (conj (mem 62 30) (cover 31 62))) :=
    Seq.witness 62 (Seq.pair y.first (Seq.gen 55 y.second.spec.second (fresh (by decide))))
  have d := Seq.obtainEx (e.weak.mp Seq.top) m (fresh (by decide)) (by decide)
  have a : Seq [mem 31 30,Slice.closure] (ex 61 Slice.first) := Alpha.convert d (by decide)
  exact a.intro.intro.proof

def pair := Lift.ordered 46 44 44
def ctx := [Slice.first,pair,mem 44 31,mem 31 30,Slice.closure]
def bound : Seq ctx (mem 46 30) := by
  have h : Seq ctx Slice.closure := Seq.top.weak.weak.weak.weak
  have c : Seq ctx Slice.first := Seq.top
  have s : Seq ctx (imp (mem 61 30) (all 33
      (imp (all 34 (imp (mem 34 33) (mem 34 61))) (mem 33 30)))) :=
    h.second.inst 61 (by decide)
  have v : Seq ctx (cover 61 30) := Alpha.convert (s.mp c.first) (by decide)
  let t := Tree.generalize 34 (Tree.generalize 37 (Tree.generalize 38
    (Tree.generalize 60 (Tree.generalize 62 PairEnvelope.boundPair))))
  have f : Seq ctx (imp (conj (cover 31 61) (cover 61 30))
      (imp (conj (mem 44 31) (mem 44 31)) (imp (Ordered.op 46 44 44) (mem 46 30)))) :=
    (((((Seq.mp.liftTree t).inst 46 (by decide)).inst 44 (by decide)).inst 44
      (by decide)).inst 31 (by decide)).inst 30 (by decide)
  let b := Tree.generalize 7 Visible.norm
  have a : Seq ctx (imp pair (Ordered.op 46 44 44)) :=
    (((Seq.mp.liftTree b).inst 46 (by decide)).inst 44 (by decide)).inst 44 (by decide)
  have r : Seq ctx (mem 44 31) := Seq.top.weak.weak
  exact ((f.mp (Seq.pair c.second v)).mp (Seq.pair r r)).mp (a.mp Seq.top.weak)

def result := imp (mem 31 30) (imp (mem 17 31) (imp (Lift.ordered 46 17 17) (mem 46 30)))
def derive : Rule Slice.closure result := by
  let Γ := [pair,mem 44 31,mem 31 30,Slice.closure]
  have e : Seq Γ (ex 61 Slice.first) :=
    ((Seq.mp.liftTree power).mp Seq.top.weak.weak.weak).mp Seq.top.weak.weak
  have d := Seq.obtainEx e bound (fresh (by decide)) (by decide)
  have a : Seq [] (imp Slice.closure result) :=
    (Seq.mp.liftTree (Tree.generalize 44 d.intro.intro.intro.intro.proof)).inst 17 (by decide)
  exact a.proof
end LTF.UG4.PairSize
