import LTF.C.Readout.Finite
import LTF.U1.Readout

/-! The positive length d in slot 70 has predecessor r. The old coordinate
library uses the inclusive interval ending at r. Slot 1 below is local to
the existential and can be reused for the exponent after elimination. -/
namespace LTF.C.Hilbert.Readout.Interval
open Formula
open Descent (edge I)
open Orbit (Q)
open OrbitCover (interval)
open Statement (inductiveAtZero)
open LTF.U1 (Rule)
open LTF.U1.Arithmetic

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def natural (i : Nat) := inductiveAtZero.change 0 i
private def start := conj (succAt 1 70) (edge Q 1 I)
private def data := conj Orbit.indices (conj length start)
private def earlier := all 2 (imp (mem 2 1) (neg (Orbit.atUnit 2)))

private def positiveStep : Rule (natural 16) (imp (succAt 16 5) (pos 5)) := by
  let Γ := [succAt 16 5,natural 16]
  -- The rise clause binds 16. Project the bottom clause before instantiation.
  have b : Seq [inductiveAtZero] (OrbitCover.bottom 0) :=
    ((Seq.mp.liftTree OrbitCover.bounds).spec.mp Seq.top).first
  have h : Seq Γ (imp (natural 16) (OrbitCover.bottom 16)) :=
    (Seq.mp.liftTree (Tree.generalize 0 b.intro.proof)).inst 16 (by decide)
  have k : Seq Γ (imp (vacuous 0) (le 0 16)) :=
    (h.mp Seq.top.weak).inst 0 (by decide)
  have w : Seq Γ (iff (mem 0 5) (le 0 16)) :=
    (Seq.top : Seq Γ (succAt 16 5)).inst 0 (by decide)
  have d : Seq Γ (pos 5) := by
    apply Seq.obtainEx (Seq.ax .empty) _ (fresh (by decide)) (by decide)
    have z : Seq (vacuous 0::Γ) (vacuous 0) := Seq.top
    apply Seq.deny (Seq.pair z (w.second.weak.mp (k.weak.mp z))).weak
    let n := all 157 (neg (conj (vacuous 157) (mem 157 5)))
    exact (Seq.top : Seq (n::vacuous 0::Γ) n).inst 0 (by decide)
  exact d.intro.intro.proof

private def fromIndex : Rule Orbit.indices (imp (edge Q 16 I) (natural 16)) := by
  let Γ := [edge Q 16 I,Orbit.indices]
  have k : Seq Γ (iff (natural 16) (ex 3 (edge Q 16 3))) :=
    (Seq.top.weak : Seq Γ Orbit.indices).inst 16 (by decide)
  have e : Seq Γ (ex 3 (edge Q 16 3)) := by
    apply Seq.deny (Seq.top.weak : Seq (all 3 (neg (edge Q 16 3))::Γ) (edge Q 16 I))
    exact (Seq.top (p := all 3 (neg (edge Q 16 3)))).inst I (by decide)
  exact (k.second.mp e).intro.intro.proof

private def atEnd : Rule data (natural 1) := by
  have h : Seq [data] data := Seq.top
  have k : Seq [data] (imp Orbit.indices (imp (edge Q 1 I) (natural 1))) :=
    (Seq.mp.liftTree (Tree.generalize 16 fromIndex)).inst 1 (by decide)
  exact ((k.mp h.first).mp h.second.second.second).intro.proof

private def ctx := [edge Q 16 I,mem 16 1,data]

private def before : Seq [mem 16 1,data] (neg (edge Q 16 I)) := by
  have h : Seq ctx data := Seq.top.weak.weak
  have n := ((Seq.mp.liftTree fromIndex).mp h.first).mp (Seq.top : Seq ctx (edge Q 16 I))
  have s : Seq ctx (imp (natural 16) (ex 5 (succAt 16 5))) :=
    (Seq.mp.liftTree (Tree.generalize 0 Orbit.successorExists)).inst 16 (by decide)
  have t : Seq ctx (imp (natural 1) (interval 1)) :=
    (Seq.mp.liftTree OrbitCover.bounds).inst 1 (by decide)
  have r := (Seq.mp.liftTree atEnd).mp h
  have b : Seq ctx (imp (mem 16 1) (imp (succAt 16 5) (le 5 1))) :=
    (t.mp r).second.spec.inst 5 (by decide)
  have w : Seq ctx (iff (mem 5 70) (le 5 1)) :=
    h.second.second.first.inst 5 (by decide)
  have m : Seq ctx (imp (mem 5 70) (imp (pos 5) (neg (hit 5)))) :=
    h.second.first.second.second.second.inst 5 (by decide)
  let Δ := succAt 16 5::ctx
  have u : Seq Δ (succAt 16 5) := Seq.top
  have p := ((Seq.mp.liftTree positiveStep).mp n.weak).mp u
  have i := w.second.weak.mp ((b.weak.mp (Seq.top.weak.weak : Seq Δ (mem 16 1))).mp u)
  have v : Seq Δ (ex 150 (conj (succAt 150 5) (edge Q 150 I))) := by
    apply Seq.deny (Seq.pair u (Seq.top.weak : Seq Δ (edge Q 16 I))).weak
    let a := all 150 (neg (conj (succAt 150 5) (edge Q 150 I)))
    exact (Seq.top : Seq (a::Δ) a).inst 16 (by decide)
  have y : Seq Δ (hit 5) := Seq.intro v.weak
  have z : Seq ctx (neg (ex 5 (succAt 16 5))) := by
    have f := Seq.gen 5 (Seq.deny y ((m.weak.mp i).mp p)) (fresh (by decide))
    exact Seq.deny f.weak Seq.top
  exact Seq.deny (s.mp n) z

def linked := conj (succAt 1 70) Reduction.positive

private def recover : Rule data linked := by
  have h : Seq [data] data := Seq.top
  have m : Seq [data] earlier :=
    Alpha.convert (Seq.gen 16 before.intro (fresh (by decide))) (by decide)
  exact (Seq.pair h.second.second.first (Seq.pair ((Seq.mp.liftTree atEnd).mp h)
    (Seq.pair h.second.second.second m))).intro.proof

private def find : Rule length (ex 1 start) := by
  have h : Seq [length] length := Seq.top
  have n : Seq [length] (neg (conj (vacuous 70) (eq I I))) := by
    let a := conj (vacuous 70) (eq I I)
    have t : Seq [a,length] a := Seq.top
    have d : Seq [a,length] (all 157 (neg (conj (vacuous 157) (mem 157 70)))) := by
      apply Seq.gen 157 _ (fresh (by decide))
      exact Seq.deny Seq.top.second (t.first.weak.inst 157 (by decide))
    exact Seq.deny d h.second.first.weak
  have r : Seq [length] (ex 1 start) := Alpha.convert (h.second.second.first.mp n) (by decide)
  exact r.intro.proof

def predecessor : Rule (conj Orbit.indices length) (ex 1 linked) := by
  let p := conj Orbit.indices length
  have h : Seq [p] p := Seq.top
  have r : Seq [p] (ex 1 linked) := by
    apply Seq.obtainEx ((Seq.mp.liftTree find).mp h.second) _ (fresh (by decide)) (by decide)
    have d : Seq [start,p] data := Seq.pair h.first.weak (Seq.pair h.second.weak Seq.top)
    exact Seq.witness 1 ((Seq.mp.liftTree recover).mp d)
  exact r.intro.proof

def ready := conj (succAt 1 70) (conj Reduction.positive Finite.laws)

def coordinateData : Rule (conj Reduction.data length) (ex 1 ready) := by
  let p := conj Reduction.data length
  have h : Seq [p] p := Seq.top
  have d := h.first
  have t := (Seq.mp.liftTree predecessor).mp (Seq.pair d.second.second.second.first.second.first h.second)
  have r : Seq [p] (ex 1 ready) := by
    apply Seq.obtainEx t _ (fresh (by decide)) (by decide)
    have w : Seq [linked,p] linked := Seq.top
    have k := ((Seq.mp.liftTree Finite.localLaws).mp d.weak).mp w.second
    exact Seq.witness 1 (Seq.pair w.first (Seq.pair w.second k))
  exact r.intro.proof

def atSize : Rule sized (ex 1 ready) := by
  have h : Seq [sized] sized := Seq.top
  have c := h.first.first.first
  exact ((Seq.mp.liftTree coordinateData).mp
    (Seq.pair c.first.first.first c.second.first)).intro.proof

#check atSize
#print axioms atSize
end LTF.C.Hilbert.Readout.Interval
