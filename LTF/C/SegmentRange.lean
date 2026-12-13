import LTF.C.ColumnSpace
import LTF.C.SegmentQuery
import LTF.C.RankPower

/-! No segment-size axiom. If a clean segment only has cells in a
smaller square, two applications of the power bound in the level put
its pair objects into one member of the level. Then use subset closure. -/
namespace LTF.C.Hilbert.SegmentRange
open Formula
open Height (clean D tests inSquare cell pairAt segments)
open Descent (edge)
open RankPower (cover)

def small := conj (clean 17) (tests D (imp (cell 17) (inSquare 60)))
def supported := all 15 (all 17 (imp (edge segments 15 17)
  (ex 60 (conj (mem 60 D) small))))
def powers := RankPower.result.change 31 D
def subsets := LevelSubset.result.change 31 D
def covers := conj (cover 60 61) (cover 61 62)
def bounds := tests 60 (cell 62)

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

private def square : Tree (imp covers bounds) := by
  let Γ := [conj (mem 42 60) (mem 43 60),covers]
  have s : Seq Γ (imp covers (all 42 (all 43 (imp (conj (mem 42 60) (mem 43 60))
      (EntryCanon.query 62 42 43))))) :=
    (Seq.mp.liftTree (Tree.generalize Stage.carrier ColumnSpace.cells)).inst 60 (by decide)
  have e := (s.mp Seq.top.weak).spec.spec.mp Seq.top
  let g := Tree.generalize 20 (Tree.generalize 21 (Tree.generalize 22 EntryCanon.canonical))
  have b : Seq Γ (iff (EntryCanon.query 62 42 43) (edge 62 42 43)) :=
    (((Seq.mp.liftTree g).inst 62 (by decide)).inst 42 (by decide)).inst 43 (by decide)
  have v := Seq.gen 43 (b.first.mp e).intro (fresh (by decide))
  have w := Seq.gen 42 v (fresh (by decide))
  have k : Seq [covers] (imp (inSquare 60) (cell 62)) :=
    (w.inst 15 (by decide)).inst 16 (by decide)
  exact (Seq.gen 15 (Seq.gen 16 k (fresh (by decide))) (fresh (by decide))).intro.proof

private def inc := all 13 (imp (mem 13 17) (mem 13 62))
private def visible := conj (inSquare D) (pairAt 13)
private def ctx := [visible,ex 16 visible,mem 13 17,small,bounds]

private def member : Seq ctx (mem 13 62) := by
  have a : Seq ctx visible := Seq.top
  have s : Seq ctx small := Seq.top.weak.weak.weak
  have b : Seq ctx bounds := Seq.top.weak.weak.weak.weak
  have t : Seq ctx (mem 13 17) := Seq.top.weak.weak
  have e : Seq ctx (cell 17) := by
    let n := all 7 (neg (conj (mem 7 17) (pairAt 7)))
    have v : Seq (n::ctx) n := Seq.top
    exact Seq.deny (Seq.pair t a.second).weak (v.inst 13 (by decide))
  have z := b.spec.spec.mp ((s.second.spec.spec.mp a.first).mp e)
  apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
  let m := conj (mem 7 62) (pairAt 7)
  have w : Seq (m::ctx) m := Seq.top
  have u := ((Seq.mp.liftTree PairExt.unique).mp w.second).mp a.second.weak
  exact eqMove u w.first (by decide)

private def includePairs : Tree (imp bounds (imp small inc)) := by
  let Γ := [mem 13 17,small,bounds]
  have s : Seq Γ small := Seq.top.weak
  have k : Seq Γ (imp (mem 13 17) (ex 15 (ex 16 visible))) := s.first.inst 13 (by decide)
  have t : Seq Γ (mem 13 62) := by
    apply Seq.obtainEx (k.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.obtainEx Seq.top member (fresh (by decide)) (by decide)
  exact (Seq.gen 13 t.intro (fresh (by decide))).intro.intro.proof

private def first := conj (mem 61 D) (cover 60 61)
private def second := conj (mem 62 D) (cover 61 62)
private def input := conj (mem 60 D) small

def contain : Tree (imp powers (imp subsets (imp input (mem 17 D)))) := by
  let Γ := [input,subsets,powers]
  have a : Seq Γ input := Seq.top
  have p : Seq Γ powers := Seq.top.weak.weak
  have s : Seq Γ subsets := Seq.top.weak
  have k : Seq Γ (all 60 (imp (mem 60 D) (ex 62 (conj (mem 62 D) (cover 60 62))))) :=
    Alpha.convert p (by decide)
  have q : Seq Γ (imp (mem 61 D) (ex 62 second)) := k.inst 61 (by decide)
  have t : Seq Γ (imp (mem 62 D) (all 33 (imp
      (all 34 (imp (mem 34 33) (mem 34 62))) (mem 33 D)))) := s.inst 62 (by decide)
  have d : Seq Γ (mem 17 D) := by
    apply Seq.obtainEx (p.spec.mp a.first) _ (fresh (by decide)) (by decide)
    have y : Seq (first::Γ) first := Seq.top
    apply Seq.obtainEx (q.weak.mp y.first) _ (fresh (by decide)) (by decide)
    let Δ := second::first::Γ
    have z : Seq Δ second := Seq.top
    have b := (Seq.mp.liftTree square).mp (Seq.pair y.second.weak z.second)
    have i := ((Seq.mp.liftTree includePairs).mp b).mp a.second.weak.weak
    have u : Seq Δ (imp (all 34 (imp (mem 34 17) (mem 34 62))) (mem 17 D)) :=
      (t.weak.weak.mp z.first).inst 17 (by decide)
    exact u.mp (Alpha.convert i (by decide))
  exact d.intro.intro.intro.proof

def derive : Tree (imp powers (imp subsets (imp supported SegmentQuery.rangeLaw))) := by
  let Γ := [edge segments 15 17,supported,subsets,powers]
  have a : Seq Γ supported := Seq.top.weak
  have p : Seq Γ powers := Seq.top.weak.weak.weak
  have b := ((Seq.mp.liftTree contain).mp p).mp Seq.top.weak.weak
  have d : Seq Γ (mem 17 D) :=
    Seq.obtainEx (a.spec.spec.mp Seq.top) (b.weak.mp Seq.top) (fresh (by decide)) (by decide)
  have f := Seq.gen 17 d.intro (fresh (by decide))
  exact (Seq.gen 15 f (fresh (by decide))).intro.intro.intro.proof

#print axioms derive
end LTF.C.Hilbert.SegmentRange
