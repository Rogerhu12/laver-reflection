import LTF.U1.Geometry
import LTF.C.Growth

namespace LTF.UG3.Iterate
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1
open Descent (edge)
open Stage (elt g)
open Statement (inductiveAtZero)

theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def natAt (i : Nat) := inductiveAtZero.change 0 i
def out (s x : Nat) := conj (elt 43) (conj (edge s x 43)
  (all 44 (imp (edge s x 44) (eq 43 44))))
def function (s : Nat) := all 13 (imp (elt 13) (ex 43 (out s 13)))
def start (u : Nat) := all 4 (imp (vacuous 4) (edge u 4 g))
def next (s u : Nat) := all 4 (all 5 (imp (succAt 4 5)
  (all 13 (all 15 (imp (edge u 4 13) (imp (edge s 13 15) (edge u 5 15)))))))
def stable (u : Nat) := conj (start u) (next 60 u)

/-- Least stable relation on natural indices with values in the carrier. -/
def test (i x : Nat) := conj (natAt i) (conj (elt x)
  (all 62 (imp (stable 62) (edge 62 i x))))
def least := all 110 (all 111 (iff (edge 61 110 111) (test 110 111)))
def data := conj (elt g) (conj (function 60) least)

private def typeStep : Rule (function 60) (imp (elt 13) (imp (edge 60 13 15) (elt 15))) := by
  let Γ := [edge 60 13 15, elt 13, function 60]
  have f : Seq Γ (function 60) := Seq.top.weak.weak
  have h : Seq Γ (elt 15) := by
    apply Seq.obtainEx (f.spec.mp Seq.top.weak) _ (fresh (by decide)) (by decide)
    have d : Seq (out 60 13::Γ) (out 60 13) := Seq.top
    have a : Seq (out 60 13::Γ) (imp (edge 60 13 15) (eq 43 15)) :=
      d.second.second.inst 15 (by decide)
    exact eqMove (a.mp Seq.top.weak) d.first rfl
  exact h.intro.intro.intro.proof

private def zero : Seq [data] (start 61) := by
  have h : Seq [data] data := Seq.top
  have a : Seq [data] (iff (edge 61 4 g) (test 4 g)) :=
    (h.second.second.inst 4 (by decide)).inst g (by decide)
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply a.second.weak.mp
  apply Seq.pair ((Seq.mp.liftTree Induction.natBase).spec.mp Seq.top)
  apply Seq.pair h.first.weak
  apply Seq.gen 62 _ (fresh (by decide))
  have r : Seq [stable 62,vacuous 4,data] (stable 62) := Seq.top
  exact (r.first.spec.mp Seq.top.weak).intro

private def step : Seq [data] (next 60 61) := by
  let Γ := [edge 60 13 15,edge 61 4 13,succAt 4 5,data]
  have h : Seq Γ data := Seq.top.weak.weak.weak
  have a : Seq Γ (iff (edge 61 4 13) (test 4 13)) :=
    (h.second.second.inst 4 (by decide)).inst 13 (by decide)
  have b : Seq Γ (iff (edge 61 5 15) (test 5 15)) :=
    (h.second.second.inst 5 (by decide)).inst 15 (by decide)
  have d := a.first.mp Seq.top.weak
  have n := ((Seq.mp.liftTree Induction.natStep).spec.mp d.first).spec.mp Seq.top.weak.weak
  have t := (((Seq.mp.liftTree typeStep).mp h.second.first).mp d.second.first).mp Seq.top
  have r : Seq (stable 62::Γ) (stable 62) := Seq.top
  have m := ((r.second.spec.spec.mp Seq.top.weak.weak.weak).spec.spec.mp
    (d.second.second.spec.weak.mp r)).mp Seq.top.weak
  have z := b.second.mp (Seq.pair n (Seq.pair t (Seq.gen 62 m.intro (fresh (by decide)))))
  have v := Seq.gen 13 (Seq.gen 15 z.intro.intro (fresh (by decide))) (fresh (by decide))
  exact Seq.gen 4 (Seq.gen 5 v.intro (fresh (by decide))) (fresh (by decide))

def closure : Rule data (stable 61) := (Seq.pair zero step).intro.proof

/-- A natural predecessor is forced even when the second predecessor
    comes without a naturalness hypothesis. -/
def inject : Rule (natAt 4) (imp (succAt 4 5) (imp (succAt 63 5) (eq 4 63))) := by
  let Γ := [succAt 63 5,succAt 4 5,natAt 4]
  have a : Seq Γ (succAt 4 5) := Seq.top.weak
  have b : Seq Γ (succAt 63 5) := Seq.top
  have t : Seq Γ (imp (natAt 4) (transitive 4)) :=
    (Seq.mp.liftTree (.generalize 0 NatTrans.derive)).inst 4 (by decide)
  have v : Seq Γ (neg (mem 4 4)) :=
    (Seq.mp.liftTree (.generalize 20 CriticalMove.noSelf)).inst 4 (by decide)
  have p : Seq Γ (iff (mem 4 5) (imp (neg (mem 4 4)) (eq 4 4))) := a.inst 4 (by decide)
  have q : Seq Γ (iff (mem 63 5) (imp (neg (mem 63 63)) (eq 63 63))) := b.inst 63 (by decide)
  have u := p.second.mp (Seq.intro (Seq.ax (.refl 4)))
  have w := q.second.mp (Seq.intro (Seq.ax (.refl 63)))
  have i : Seq Γ (iff (mem 63 5) (imp (neg (mem 63 4)) (eq 63 4))) := a.inst 63 (by decide)
  have j : Seq Γ (iff (mem 4 5) (imp (neg (mem 4 63)) (eq 4 63))) := b.inst 4 (by decide)
  have c : Seq Γ (imp (mem 63 4) (all 2 (imp (mem 2 63) (mem 2 4)))) :=
    (t.mp Seq.top.weak.weak).inst 63 (by decide)
  have z : Seq Γ (eq 4 63) := by
    apply Seq.raa _ (Seq.top (p := neg (eq 4 63)))
    have no : Seq (neg (eq 4 63)::Γ) (neg (eq 63 4)) := by
      apply Seq.deny (Seq.ax (.refl 4))
      exact eqMove (Seq.top (p := eq 63 4)) (Seq.top (p := neg (eq 4 63))).weak rfl
    have d : Seq (neg (eq 4 63)::Γ) (mem 63 4) := Seq.raa ((i.first.mp w).weak.weak.mp Seq.top) no.weak
    have e : Seq (neg (eq 4 63)::Γ) (imp (mem 4 63) (mem 4 4)) :=
      (c.weak.mp d).inst 4 (by decide)
    exact (j.first.mp u).weak.mp (Seq.deny (e.weak.mp Seq.top) v.weak.weak)
  exact z.intro.intro.intro.proof

end LTF.UG3.Iterate
