import LTF.UG2.AbsGraph
import LTF.U1.Adjunction

/-! Bound both witnesses to a rank presentation. The comparison value
at the top is unique. Every lower value occurs in the top stage by
using its inclusion in itself in the stage equation. -/
namespace LTF.UG2.Absolute.RankTest
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 (Rule)
open LTF.U1.Junk (clearSlots add adjoin)
open LTF.UG2.Relation (fresh)
open Ordered (op)
open EntryCanon (query)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sub (x y : Nat) := all 76 (imp (mem 76 x) (mem 76 y))
def earlier (a x b v : Nat) := conj (mem b a) (conj (query 70 b v) (sub x v))
def test (a x : Nat) := ex 74 (ex 75 (earlier a x 74 75))
def recursion (a v : Nat) := all 73 (iff (mem 73 v) (test a 73))
def laws := all 71 (all 72 (imp (query 70 71 72) (recursion 71 72)))
def matrix := conj (succAt 64 69) (conj (functionOn 70 69)
  (conj (query 70 64 68) laws))

-- Specialize C.Tuple.domain to the graph and domain clauses only.
private def injAll : Seq [] (all 30 (all 31 (all 32 (all 33 (all 34
    (imp (op 30 31 32) (imp (op 30 33 34) (conj (eq 31 33) (eq 32 34))))))))) :=
  ⟨.generalize 30 (.generalize 31 (.generalize 32 (.generalize 33
    (.generalize 34 Ordered.inject))))⟩

private def domainInj : Seq [] (imp (op 16 37 38) (imp (op 16 31 32)
    (conj (eq 37 31) (eq 38 32)))) :=
  ((((injAll.inst 16 (by decide)).inst 37 (by decide)).inst 38 (by decide)).inst
    31 (by decide)).inst 32 (by decide)

/-- Any successful lookup in a function is at a member of its domain.
The first graph condition supplies a presentation of the very same
pair as the one used in the lookup. -/
private def domain : Tree (imp (functionOn 30 33) (imp (query 30 31 32) (mem 31 33))) := by
  let Δ := [query 30 31 32,functionOn 30 33]
  let h := conj (mem 16 30) (op 16 31 32)
  let item := conj (mem 37 33) (op 16 37 38)
  have m : Seq Δ (functionOn 30 33) := Seq.top.weak
  have t : Seq Δ (query 30 31 32) := Seq.top
  have k : Seq Δ (imp (mem 16 30) (ex 37 (ex 38 item))) :=
    m.first.inst 16 (by decide)
  have g : Seq Δ (mem 31 33) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have u : Seq (h::Δ) h := Seq.top
    apply Seq.obtainEx (k.weak.mp u.first) _ (fresh (by decide)) (by decide)
    have z : Seq (ex 38 item::h::Δ) (ex 38 item) := Seq.top
    apply Seq.obtainEx z _ (fresh (by decide)) (by decide)
    have a : Seq (item::ex 38 item::h::Δ) item := Seq.top
    have e := ((Seq.mp.liftTree domainInj.proof).mp a.second).mp u.second.weak.weak
    exact eqMove e.first a.first rfl
  exact g.intro.intro.proof

private def toSucc : Rule (add 60 60 65) (succAt 60 65) := by
  let p := add 60 60 65
  have h : Seq [p] p := Seq.top
  have u : Seq [p] (conj (imp (mem 7 60) (mem 7 65))
      (imp (mem 7 65) (imp (neg (mem 7 60)) (eq 7 60)))) :=
    h.second.inst 7 (by decide)
  have y : Seq [p] (imp (imp (neg (mem 7 60)) (eq 7 60)) (mem 7 65)) := by
    apply Seq.intro
    let Δ := [neg (mem 7 65),imp (neg (mem 7 60)) (eq 7 60),p]
    have n : Seq Δ (neg (mem 7 65)) := Seq.top
    have v : Seq Δ (imp (neg (mem 7 60)) (eq 7 60)) := Seq.top.weak
    have m : Seq Δ (neg (mem 7 60)) := Seq.deny (u.first.weak.weak.weak.mp Seq.top) n.weak
    exact Seq.raa h.first.weak.weak (eqMove (v.mp m) n rfl)
  exact (Seq.gen 7 (Seq.pair u.second y) (clearSlots (by decide))).intro.proof

private def oneMore : Seq [] (all 60 (ex 65 (succAt 60 65))) := by
  have h : Seq [] (ex 65 (add 60 60 65)) :=
    (Seq.mp.liftTree adjoin).spec.inst 60 (by decide)
  exact ⟨Tree.generalize 60 ((Stage.liftEx 65 toSucc).mp h.proof)⟩

private def lower : Rule matrix (imp (query 70 36 37) (imp (mem 36 64) (mem 37 68))) := by
  let Γ := [mem 36 64,query 70 36 37,matrix]
  have h : Seq Γ matrix := Seq.top.weak.weak
  have a : Seq Γ (imp (query 70 64 68) (recursion 64 68)) :=
    (h.second.second.second.inst 64 (by decide)).inst 68 (by decide)
  have b : Seq Γ (iff (mem 37 68) (test 64 37)) :=
    (a.mp h.second.second.first).inst 37 (by decide)
  have m : Seq Γ (earlier 64 37 36 37) := Seq.pair Seq.top
    (Seq.pair Seq.top.weak (Seq.gen 76 (Seq.self _) (fresh (by decide))))
  have u : Seq Γ (ex 75 (earlier 64 37 36 75)) := by
    apply Seq.deny m.weak
    exact (Seq.top (p := all 75 (neg (earlier 64 37 36 75)))).inst 37 (by decide)
  have v : Seq Γ (test 64 37) := by
    apply Seq.deny u.weak
    exact (Seq.top (p := all 74 (neg (ex 75 (earlier 64 37 74 75))))).inst 36 (by decide)
  exact (b.second.mp v).intro.intro.intro.proof

private def upper : Rule matrix (imp (query 70 36 37) (imp (eq 36 64) (eq 37 68))) := by
  let Γ := [eq 36 64,query 70 36 37,matrix]
  have h : Seq Γ matrix := Seq.top.weak.weak
  have e : Seq Γ (eq 36 64) := Seq.top
  have q : Seq Γ (query 70 36 37) := Seq.top.weak
  have u : Seq Γ (query 70 64 37) := eqMove e q (by decide)
  have a : Seq Γ (iff (mem 64 69) (imp (neg (mem 64 64)) (eq 64 64))) :=
    h.first.inst 64 (by decide)
  have b := a.second.mp (Seq.intro (Seq.ax (.refl 64)))
  have s : Seq Γ (imp (Coordinate.total 70 69) (Coordinate.single 70 69)) :=
    ((Seq.mp.liftTree Coordinate.unique).inst 70 (by decide)).inst 69 (by decide)
  have t : Seq Γ (imp (mem 64 69) (Coordinate.singleAt 70 64)) :=
    (s.mp h.second.first.second).inst 64 (by decide)
  have y : Seq Γ (imp (query 70 64 37) (imp (query 70 64 68) (eq 37 68))) :=
    ((t.mp b).inst 37 (by decide)).inst 68 (by decide)
  exact ((y.mp u).mp h.second.second.first).intro.intro.intro.proof

private def range : Rule matrix (imp (succAt 68 77) (AtomicClause.maps 70 69 77)) := by
  let Γ := [query 70 36 37,succAt 68 77,matrix]
  have h : Seq Γ matrix := Seq.top.weak.weak
  have q : Seq Γ (query 70 36 37) := Seq.top
  have s : Seq Γ (succAt 68 77) := Seq.top.weak
  have a : Seq Γ (iff (mem 36 69) (imp (neg (mem 36 64)) (eq 36 64))) :=
    h.first.inst 36 (by decide)
  have b : Seq Γ (iff (mem 37 77) (imp (neg (mem 37 68)) (eq 37 68))) :=
    s.inst 37 (by decide)
  have p := Tree.generalize 30 (Tree.generalize 33 (Tree.generalize 31
    (Tree.generalize 32 domain)))
  have d : Seq Γ (imp (functionOn 70 69) (imp (query 70 36 37) (mem 36 69))) :=
    ((((Seq.mp.liftTree p).inst 70 (by decide)).inst 69 (by decide)).inst 36
      (by decide)).inst 37 (by decide)
  have t := a.first.mp ((d.mp h.second.first).mp q)
  have f := ((Seq.mp.liftTree lower).mp h).mp q
  have g := ((Seq.mp.liftTree upper).mp h).mp q
  have k : Seq (neg (mem 37 68)::Γ) (neg (mem 36 64)) :=
    Seq.deny (f.weak.weak.mp Seq.top) Seq.top.weak
  have v := b.second.mp (g.weak.mp (t.weak.mp k)).intro
  have m := Seq.gen 36 (Seq.gen 37 v.intro (fresh (by decide))) (fresh (by decide))
  have l : Seq [succAt 68 77,matrix] matrix := Seq.top.weak
  exact (Seq.pair l.second.first m).intro.intro.proof

def ctx := [here 68,here 64,region]

def inside : Seq (matrix::ctx) (bothHere 69 70) := by
  let Γ := matrix::ctx
  have h : Seq Γ matrix := Seq.top
  have r : Seq Γ region := Seq.top.weak.weak.weak
  have u : Seq Γ (imp (here 64) (all 62 (imp (succAt 64 62) (here 62)))) :=
    r.second.first.inst 64 (by decide)
  have v : Seq Γ (imp (here 68) (all 62 (imp (succAt 68 62) (here 62)))) :=
    r.second.first.inst 68 (by decide)
  have y : Seq Γ (imp (succAt 64 69) (here 69)) :=
    (u.mp Seq.top.weak.weak).inst 69 (by decide)
  have x : Seq Γ (imp (succAt 68 77) (here 77)) :=
    (v.mp Seq.top.weak).inst 77 (by decide)
  have a := y.mp h.first
  have s : Seq Γ (imp region (imp (bothHere 69 77)
      (imp (AtomicClause.maps 70 69 77) (here 70)))) :=
    (((Seq.mp.liftTree mapSmall.proof).inst 70 (by decide)).inst 69 (by decide)).inst 77
      (by decide)
  have e : Seq Γ (ex 77 (succAt 68 77)) :=
    Alpha.convert ((Seq.mp.liftTree oneMore.proof).inst 68 (by decide)) (by decide)
  have b : Seq Γ (here 70) := by
    apply Seq.obtainEx e _ (fresh (by decide)) (by decide)
    have m := ((Seq.mp.liftTree range).mp h.weak).mp (Seq.top (p := succAt 68 77))
    exact ((s.mp r).weak.mp (Seq.pair a.weak (x.weak.mp Seq.top))).mp m
  exact Seq.pair a b

end LTF.UG2.Absolute.RankTest
