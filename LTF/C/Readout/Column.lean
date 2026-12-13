import LTF.C.Readout.Kernel
import LTF.C.Readout.Orbit
import LTF.C.Readout.Closure
import LTF.C.Readout.Kill
import LTF.C.Readout.Right

/-!
# One nonunit column for a whole initial segment

At a new index the old witness is retained if it works. Otherwise use a
nonunit killed by the new row. Comparability shows that it works on every
earlier nonunit row as well. All choices are local existential eliminations.
-/
namespace LTF.C.Hilbert.Readout.Column
open Formula
open Descent (edge I)
open Stage (elt g)
open Orbit (Q)
open OrbitClosure (hit)
open Kernel (kills side)
open Statement (inductiveAtZero)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def point (z : Nat) := conj (hit z) (conj (elt z) (neg (eq z I)))
def test (z x : Nat) := imp (neg (eq x I)) (kills x z)
def block (n z : Nat) := all 16 (imp (mem 16 n)
  (all 17 (imp (edge Q 16 17) (test z 17))))
def works (n z : Nat) := conj (point z) (block n z)
def pick (n : Nat) := ex 65 (works n 65)
def common (z : Nat) := all 60 (imp (hit 60) (test z 60))
def laws := conj (point g) (conj LeftGraph.laws (conj Kernel.comparable Kill.orbitResult))

private def initial : Seq [laws] (Induction.base (pick 0)) := by
  change Seq [laws] (all 4 (imp (vacuous 4) (pick 4)))
  have h : Seq [laws] laws := Seq.top
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [vacuous 4,laws]
  have w : Seq Γ (works 4 g) := by
    apply Seq.pair h.first.weak
    apply Seq.gen 16 _ (fresh (by decide))
    have f : Seq Γ (neg (mem 16 4)) := (Seq.top (p:=vacuous 4)).inst 16 (by decide)
    exact Seq.intro (Seq.boom Seq.top f.weak)
  apply Seq.deny w.weak
  have n : Seq (all 65 (neg (works 4 65))::Γ) (all 65 (neg (works 4 65))) := Seq.top
  exact n.inst g (by decide)

private def ctx := [LeftGraph.value 4 3,works 4 65,succAt 4 5,
  inductiveAtZero.change 0 4,laws]
private def needed := neg (test 65 3)
private def alt := conj (hit 61) (conj (elt 61) (conj (neg (eq 61 I)) (kills 3 61)))
private def rejected := needed :: ctx
private def replaceCtx := alt :: rejected
private def failed : Seq rejected (neg (kills 3 65)) := by
  have d : Seq rejected needed := Seq.top
  exact Seq.deny Seq.top.weak.intro d.weak

private def replacement : Seq rejected (ex 61 alt) := by
  have t : Seq rejected laws := Seq.top.weak.weak.weak.weak.weak
  have a : Seq rejected (LeftGraph.value 4 3) := Seq.top.weak
  have n : Seq rejected (neg (eq 3 I)) := by
    have z : Seq rejected needed := Seq.top
    exact Seq.deny (Seq.intro (Seq.boom Seq.top.weak Seq.top)) z.weak
  have q : Seq rejected (hit 3) := by
    apply Seq.deny a.second.first.weak
    have h : Seq (all 13 (neg (edge Q 13 3))::rejected) (all 13 (neg (edge Q 13 3))) := Seq.top
    exact h.inst 4 (by decide)
  have d : Seq rejected (imp (elt 3) (imp (neg (eq 3 I)) (imp (hit 3) (ex 61 alt)))) :=
    t.second.second.second.inst 3 (by decide)
  exact ((d.mp a.first).mp n).mp q

private def earlier : Seq replaceCtx (block 4 61) := by
  have t : Seq replaceCtx laws := Seq.top.weak.weak.weak.weak.weak.weak
  have a : Seq replaceCtx (LeftGraph.value 4 3) := Seq.top.weak.weak
  have p : Seq replaceCtx (works 4 65) := Seq.top.weak.weak.weak
  have b : Seq replaceCtx alt := Seq.top
  have s : Seq replaceCtx (imp (conj (elt 17) (elt 3))
      (imp (side 17 3 65) (neg (side 3 17 61)))) :=
    (((t.second.second.first.inst 17 (by decide)).inst 3 (by decide)).inst 65
      (by decide)).inst 61 (by decide)
  have u : Seq replaceCtx (imp (edge Q 16 17) (elt 17)) :=
    (t.second.first.second.first.inst 16 (by decide)).inst 17 (by decide)
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.gen 17 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Δ := neg (eq 17 I)::edge Q 16 17::mem 16 4::replaceCtx
  have old : Seq Δ (kills 17 65) :=
    ((p.second.spec.weak.mp Seq.top).spec.weak.mp Seq.top).weak.mp Seq.top
  have e : Seq Δ (elt 17) := u.weak.weak.weak.mp Seq.top.weak
  have good : Seq Δ (side 17 3 65) := Seq.pair p.first.second.first.weak.weak.weak
    (Seq.pair old failed.weak.weak.weak.weak)
  have z := (s.weak.weak.weak.mp (Seq.pair e a.first.weak.weak.weak)).mp good
  exact Seq.raa (Seq.pair b.second.first.weak.weak.weak.weak
    (Seq.pair b.second.second.second.weak.weak.weak.weak Seq.top)) z.weak

private def newIndex (z : Nat) := imp (works 4 z) (imp (test z 3) (works 5 z))

private def append : Seq [succAt 4 5,LeftGraph.value 4 3] (newIndex 65) := by
  let Γ := [test 65 3,works 4 65,succAt 4 5,LeftGraph.value 4 3]
  have v : Seq Γ (LeftGraph.value 4 3) := Seq.top.weak.weak.weak
  have e : Seq Γ (succAt 4 5) := Seq.top.weak.weak
  have w : Seq Γ (works 4 65) := Seq.top.weak
  have u : Seq Γ (test 65 3) := Seq.top
  have j : Seq Γ (imp (edge Q 4 17) (eq 3 17)) := v.second.second.inst 17 (by decide)
  have h : Seq Γ (iff (mem 16 5) (imp (neg (mem 16 4)) (eq 16 4))) :=
    e.inst 16 (by decide)
  have d : Seq Γ (block 5 65) := by
    apply Seq.gen 16 _ (fresh (by decide))
    apply Seq.intro
    apply Seq.gen 17 _ (fresh (by decide))
    apply Seq.intro
    let Δ := neg (test 65 17)::edge Q 16 17::mem 16 5::Γ
    have k : Seq Δ (neg (mem 16 4)) :=
      Seq.deny ((w.second.spec.weak.weak.weak.weak.mp Seq.top).spec.mp Seq.top.weak.weak)
        Seq.top.weak
    have m : Seq Δ (eq 16 4) := (h.first.weak.weak.weak.mp Seq.top.weak.weak).mp k
    have i : Seq Δ (edge Q 4 17) := eqMove m
      (Seq.top.weak : Seq Δ (edge Q 16 17)) (by decide)
    have y : Seq Δ (test 65 17) := eqMove (j.weak.weak.weak.mp i) u.weak.weak.weak (by decide)
    exact Seq.raa y Seq.top
  exact (Seq.pair w.first d).intro.intro

private def extendColumn : Seq ctx (all 65 (newIndex 65)) := by
  have d := Seq.gen 65 append (fresh (by decide))
  exact ((Seq.mp.liftTree d.intro.intro.proof).mp Seq.top).mp Seq.top.weak.weak

private def alternative : Seq rejected (pick 5) := by
  apply Seq.obtainEx replacement _ (fresh (by decide)) (by decide)
  have b : Seq replaceCtx alt := Seq.top
  have p : Seq replaceCtx (works 4 61) :=
    Seq.pair (Seq.pair b.first (Seq.pair b.second.first b.second.second.first)) earlier
  have t : Seq replaceCtx (newIndex 61) := extendColumn.weak.weak.inst 61 (by decide)
  have w := (t.mp p).mp b.second.second.second.weak.intro
  apply Seq.deny w.weak
  have n : Seq (all 65 (neg (works 5 65))::replaceCtx) (all 65 (neg (works 5 65))) := Seq.top
  exact n.inst 61 (by decide)

private def atStep : Seq ctx (pick 5) := by
  have w : Seq ctx (works 4 65) := Seq.top.weak
  have l := extendColumn.spec.mp w
  have s : Seq (test 65 3::ctx) (pick 5) := Seq.witness 65 (l.weak.mp Seq.top)
  have n : Seq (neg (pick 5)::ctx) (neg (test 65 3)) :=
    Seq.deny (s.intro.weak.weak.mp Seq.top) Seq.top.weak
  exact Seq.raa (alternative.intro.weak.mp n) Seq.top

private def advance : Seq [laws] (Induction.onNaturals (pick 0)) := by
  change Seq [laws] (all 4 (imp (inductiveAtZero.change 0 4) (imp (pick 4)
    (all 5 (imp (succAt 4 5) (pick 5))))))
  have t : Seq [laws] laws := Seq.top
  have f : Seq [laws] (imp (inductiveAtZero.change 0 4) (LeftGraph.fiber 4)) :=
    t.second.first.first.inst 4 (by decide)
  apply Seq.gen 4 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 5 _ (fresh (by decide))
  apply Seq.intro
  let Δ := [succAt 4 5,pick 4,inductiveAtZero.change 0 4,laws]
  have p : Seq Δ (pick 4) := Seq.top.weak
  apply Seq.obtainEx p _ (fresh (by decide)) (by decide)
  have h : Seq (works 4 65::Δ) (LeftGraph.fiber 4) := f.weak.weak.weak.weak.mp Seq.top.weak.weak.weak
  apply Seq.obtainEx h _ (fresh (by decide)) (by decide)
  exact ((atStep.intro.intro.intro.weak.weak.mp Seq.top).weak.mp Seq.top).weak.mp Seq.top

def uniform : Tree (imp laws (Induction.result (pick 0))) := by
  have t := Induction.guardedProof (pick 0) ⟨by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree t).mp initial).mp advance).intro.proof

def inputs : Tree (imp Reduction.data laws) := by
  have h : Seq [Reduction.data] Reduction.data := Seq.top
  have a := (Seq.mp.liftTree LeftGraph.derive).mp h
  have c := (Seq.mp.liftTree OrbitClosure.derive).mp h
  have k := ((Seq.mp.liftTree Kill.orbit).mp h).mp c
  have r := (Seq.mp.liftTree Kernel.fromData).mp h
  have l := (Seq.mp.liftTree RightPower.generator).mp h
  have u := (Seq.mp.liftTree OrbitClosure.generator).mp h
  exact (Seq.pair (Seq.pair u (Seq.pair h.second.first.first.second l))
    (Seq.pair a (Seq.pair r k))).intro.proof

def prefixProof : Tree (imp Reduction.data (Induction.result (pick 0))) := by
  have h : Seq [Reduction.data] laws := (Seq.mp.liftTree inputs).mp Seq.top
  exact ((Seq.mp.liftTree uniform).mp h).intro.proof

end LTF.C.Hilbert.Readout.Column
